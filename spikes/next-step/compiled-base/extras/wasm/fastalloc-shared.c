// Probe: size-class free lists for small blocks, in front of emscripten's dlmalloc.
// Single-threaded only. Link with:
//   -Wl,--wrap=malloc -Wl,--wrap=free -Wl,--wrap=free_sized -Wl,--wrap=realloc -Wl,--wrap=calloc
// Small blocks (<= MAXSMALL bytes) live in 64 KiB pages aligned to 64 KiB; page_cls[addr >> 16]
// names a page's size class (0: not ours), so free() needs no size and no header.
#include <stddef.h>
#include <stdint.h>
#include <string.h>
void *__real_malloc(size_t); void __real_free(void *); void *__real_realloc(void *, size_t); void *__real_calloc(size_t, size_t);
void *aligned_alloc(size_t, size_t);
#define PAGE_SHIFT 16
#define PAGE ((size_t)1 << PAGE_SHIFT)
#define MAXSMALL 256
#define NCLS (MAXSMALL / 16 + 1)
void *lean_st_fl[NCLS];
#define fl lean_st_fl
static char *bump[NCLS], *bump_end[NCLS];
static uint8_t page_cls[1 << 16]; // 4 GiB of address space
unsigned long fa_pages;

static __attribute__((noinline)) void *refill(size_t cls) {
  size_t sz = cls * 16;
  if (bump[cls] == 0 || bump[cls] + sz > bump_end[cls]) {
    char *p = (char *)aligned_alloc(PAGE, PAGE);
    if (!p) return 0;
    page_cls[(uintptr_t)p >> PAGE_SHIFT] = (uint8_t)cls;
    bump[cls] = p; bump_end[cls] = p + PAGE; fa_pages++;
  }
  void *r = bump[cls]; bump[cls] += sz; return r;
}
void *__wrap_malloc(size_t n) {
  if (__builtin_expect(n - 1 < MAXSMALL, 1)) {
    size_t cls = (n + 15) >> 4;
    void *p = fl[cls];
    if (__builtin_expect(p != 0, 1)) { fl[cls] = *(void **)p; return p; }
    return refill(cls);
  }
  return __real_malloc(n);
}
void __wrap_free(void *p) {
  if (!p) return;
  size_t cls = page_cls[(uintptr_t)p >> PAGE_SHIFT];
  if (__builtin_expect(cls != 0, 1)) { *(void **)p = fl[cls]; fl[cls] = p; return; }
  __real_free(p);
}
void __wrap_free_sized(void *p, size_t n) { (void)n; __wrap_free(p); }
void *__wrap_realloc(void *p, size_t n) {
  if (!p) return __wrap_malloc(n);
  size_t cls = page_cls[(uintptr_t)p >> PAGE_SHIFT];
  if (cls == 0) return __real_realloc(p, n);
  size_t old = cls * 16;
  if (n != 0 && n <= old) return p;
  void *q = __wrap_malloc(n);
  if (q) { memcpy(q, p, old < n ? old : n); __wrap_free(p); }
  return q;
}
void *__wrap_calloc(size_t a, size_t b) {
  size_t n = a * b;
  if (n - 1 < MAXSMALL && (b == 0 || n / b == a)) { void *p = __wrap_malloc(n); if (p) memset(p, 0, n); return p; }
  return __real_calloc(a, b);
}
// for the page's JavaScript (payload strings): an exported name that --wrap does not hide
__attribute__((used)) void *fa_malloc(size_t n) { return __wrap_malloc(n); }
