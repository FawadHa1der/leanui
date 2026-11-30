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
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_uint32_to_uint8(uint32_t);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
uint32_t lean_uint32_shift_right(uint32_t, uint32_t);
LEAN_EXPORT lean_object* t_append_slow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* t_push_slow(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_pushSlow___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* t_append_slow(lean_object* v_b_1_, lean_object* v_s_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; lean_object* v___x_8_; 
v___x_3_ = lean_string_to_utf8(v_s_2_);
lean_dec_ref(v_s_2_);
v___x_4_ = lean_unsigned_to_nat(0u);
v___x_5_ = lean_byte_array_size(v_b_1_);
v___x_6_ = lean_byte_array_size(v___x_3_);
v___x_7_ = 0;
v___x_8_ = lean_byte_array_copy_slice(v___x_3_, v___x_4_, v_b_1_, v___x_5_, v___x_6_, v___x_7_);
lean_dec_ref(v___x_3_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* t_push_slow(lean_object* v_b_9_, uint32_t v_x_10_){
_start:
{
uint8_t v___x_11_; lean_object* v___x_12_; uint32_t v___x_13_; uint32_t v___x_14_; uint8_t v___x_15_; lean_object* v___x_16_; uint32_t v___x_17_; uint32_t v___x_18_; uint8_t v___x_19_; lean_object* v___x_20_; uint32_t v___x_21_; uint32_t v___x_22_; uint8_t v___x_23_; lean_object* v___x_24_; 
v___x_11_ = lean_uint32_to_uint8(v_x_10_);
v___x_12_ = lean_byte_array_push(v_b_9_, v___x_11_);
v___x_13_ = 8;
v___x_14_ = lean_uint32_shift_right(v_x_10_, v___x_13_);
v___x_15_ = lean_uint32_to_uint8(v___x_14_);
v___x_16_ = lean_byte_array_push(v___x_12_, v___x_15_);
v___x_17_ = 16;
v___x_18_ = lean_uint32_shift_right(v_x_10_, v___x_17_);
v___x_19_ = lean_uint32_to_uint8(v___x_18_);
v___x_20_ = lean_byte_array_push(v___x_16_, v___x_19_);
v___x_21_ = 24;
v___x_22_ = lean_uint32_shift_right(v_x_10_, v___x_21_);
v___x_23_ = lean_uint32_to_uint8(v___x_22_);
v___x_24_ = lean_byte_array_push(v___x_20_, v___x_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_pushSlow___boxed(lean_object* v_b_25_, lean_object* v_x_26_){
_start:
{
uint32_t v_x_boxed_27_; lean_object* v_res_28_; 
v_x_boxed_27_ = lean_unbox_uint32(v_x_26_);
lean_dec(v_x_26_);
v_res_28_ = t_push_slow(v_b_25_, v_x_boxed_27_);
return v_res_28_;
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
