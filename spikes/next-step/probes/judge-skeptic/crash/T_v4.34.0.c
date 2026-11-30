// Lean compiler output
// Module: T
// Imports: public import Init public meta import Init
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lean_string_to_utf8(lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
LEAN_EXPORT lean_object* l_f(lean_object*);
LEAN_EXPORT lean_object* l_g(lean_object*);
LEAN_EXPORT lean_object* l_g___boxed(lean_object*);
LEAN_EXPORT lean_object* l_h(lean_object*);
LEAN_EXPORT lean_object* l_f(lean_object* v_s_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_string_to_utf8(v_s_1_);
v___x_3_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
lean_ctor_set(v___x_3_, 1, v_s_1_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_g(lean_object* v_s_4_){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_string_to_utf8(v_s_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_g___boxed(lean_object* v_s_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l_g(v_s_6_);
lean_dec_ref(v_s_6_);
return v_res_7_;
}
}
LEAN_EXPORT lean_object* l_h(lean_object* v_s_8_){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; 
lean_inc_ref(v_s_8_);
v___x_9_ = lean_string_to_utf8(v_s_8_);
v___x_10_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v_s_8_);
return v___x_10_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_T(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
