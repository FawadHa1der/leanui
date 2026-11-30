// Lean compiler output
// Module: OwnInc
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_List_replicateTR___redArg(lean_object*, lean_object*);
lean_object* lean_string_mk(lean_object*);
lean_object* lean_mk_empty_byte_array(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stdout();
lean_object* l_List_head_x3f___redArg(lean_object*);
lean_object* l_String_Slice_toNat_x3f(lean_object*);
LEAN_EXPORT lean_object* l_appendUtf8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_appendUtf8___boxed(lean_object*, lean_object*);
static const lean_string_object l_mk___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "h-"};
static const lean_object* l_mk___closed__0 = (const lean_object*)&l_mk___closed__0_value;
LEAN_EXPORT lean_object* l_mk___closed__1___boxed__const__1;
static lean_once_cell_t l_mk___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_mk___closed__1;
static lean_once_cell_t l_mk___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_mk___closed__2;
LEAN_EXPORT lean_object* l_mk(lean_object*);
static lean_once_cell_t l_round___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_round___closed__0;
LEAN_EXPORT lean_object* l_round(lean_object*);
LEAN_EXPORT lean_object* l_round___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "rounds "};
static const lean_object* l_main___closed__0 = (const lean_object*)&l_main___closed__0_value;
static const lean_string_object l_main___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ", checksum "};
static const lean_object* l_main___closed__1 = (const lean_object*)&l_main___closed__1_value;
LEAN_EXPORT lean_object* _lean_main(lean_object*);
LEAN_EXPORT lean_object* l_main___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_appendUtf8___boxed(lean_object* v_b_3_, lean_object* v_s_4_){
_start:
{
lean_object* v_res_5_; 
v_res_5_ = ({ lean_object *a_ = v_b_3_; lean_object *s_ = v_s_4_; size_t n_ = lean_sarray_size(a_); size_t k_ = lean_string_size(s_) - 1; if (LEAN_LIKELY(lean_is_exclusive(a_) && lean_sarray_capacity(a_) - n_ >= k_)) { __builtin_memcpy(lean_sarray_cptr(a_) + n_, lean_string_cstr(s_), k_); lean_to_sarray(a_)->m_size = n_ + k_; } else { extern lean_object *lean_string_to_utf8(lean_object *); extern lean_object *lean_byte_array_copy_slice(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, uint8_t); lean_inc(s_); lean_object *t_ = lean_string_to_utf8(s_); a_ = lean_byte_array_copy_slice(t_, lean_box(0), a_, lean_box(n_), lean_box(k_), 0); lean_dec_ref(t_); } a_; });
lean_dec_ref(v_s_4_);
return v_res_5_;
}
}
static lean_object* _init_l_mk___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_7_; lean_object* v___x_8_; 
v___x_7_ = 120;
v___x_8_ = lean_box_uint32(v___x_7_);
return v___x_8_;
}
}
static lean_object* _init_l_mk___closed__1(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_9_ = lean_unsigned_to_nat(40u);
v___x_10_ = l_mk___closed__1___boxed__const__1;
v___x_11_ = l_List_replicateTR___redArg(v___x_9_, v___x_10_);
return v___x_11_;
}
}
static lean_object* _init_l_mk___closed__2(void){
_start:
{
lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_12_ = lean_obj_once(&l_mk___closed__1, &l_mk___closed__1_once, _init_l_mk___closed__1);
v___x_13_ = lean_string_mk(v___x_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_mk(lean_object* v_n_14_){
_start:
{
lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_15_ = ((lean_object*)(l_mk___closed__0));
v___x_16_ = l_Nat_reprFast(v_n_14_);
v___x_17_ = lean_string_append(v___x_15_, v___x_16_);
lean_dec_ref(v___x_16_);
v___x_18_ = lean_obj_once(&l_mk___closed__2, &l_mk___closed__2_once, _init_l_mk___closed__2);
v___x_19_ = lean_string_append(v___x_17_, v___x_18_);
return v___x_19_;
}
}
static lean_object* _init_l_round___closed__0(void){
_start:
{
lean_object* v___x_20_; lean_object* v_keep_21_; 
v___x_20_ = lean_unsigned_to_nat(8u);
v_keep_21_ = lean_mk_empty_byte_array(v___x_20_);
return v_keep_21_;
}
}
LEAN_EXPORT lean_object* l_round(lean_object* v_i_22_){
_start:
{
lean_object* v_s_24_; lean_object* v_keep_25_; lean_object* v_b1_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___y_32_; lean_object* v___x_37_; lean_object* v___x_38_; uint8_t v___x_39_; 
v_s_24_ = l_mk(v_i_22_);
v_keep_25_ = lean_obj_once(&l_round___closed__0, &l_round___closed__0_once, _init_l_round___closed__0);
v_b1_26_ = ({ lean_object *a_ = v_keep_25_; lean_object *s_ = v_s_24_; size_t n_ = lean_sarray_size(a_); size_t k_ = lean_string_size(s_) - 1; if (LEAN_LIKELY(lean_is_exclusive(a_) && lean_sarray_capacity(a_) - n_ >= k_)) { __builtin_memcpy(lean_sarray_cptr(a_) + n_, lean_string_cstr(s_), k_); lean_to_sarray(a_)->m_size = n_ + k_; } else { extern lean_object *lean_string_to_utf8(lean_object *); extern lean_object *lean_byte_array_copy_slice(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, uint8_t); lean_inc(s_); lean_object *t_ = lean_string_to_utf8(s_); a_ = lean_byte_array_copy_slice(t_, lean_box(0), a_, lean_box(n_), lean_box(k_), 0); lean_dec_ref(t_); } a_; });
v___x_27_ = lean_byte_array_size(v_b1_26_);
lean_dec_ref(v_b1_26_);
v___x_28_ = lean_nat_add(v___x_27_, v___x_27_);
v___x_29_ = lean_string_length(v_s_24_);
v___x_30_ = lean_nat_add(v___x_28_, v___x_29_);
lean_dec(v___x_28_);
v___x_37_ = lean_string_utf8_byte_size(v_s_24_);
v___x_38_ = lean_unsigned_to_nat(2u);
v___x_39_ = lean_nat_dec_le(v___x_38_, v___x_37_);
if (v___x_39_ == 0)
{
lean_dec_ref(v_s_24_);
goto v___jp_35_;
}
else
{
lean_object* v___x_40_; lean_object* v___x_41_; uint8_t v___x_42_; 
v___x_40_ = ((lean_object*)(l_mk___closed__0));
v___x_41_ = lean_unsigned_to_nat(0u);
v___x_42_ = lean_string_memcmp(v_s_24_, v___x_40_, v___x_41_, v___x_41_, v___x_38_);
lean_dec_ref(v_s_24_);
if (v___x_42_ == 0)
{
goto v___jp_35_;
}
else
{
lean_object* v___x_43_; 
v___x_43_ = lean_unsigned_to_nat(1u);
v___y_32_ = v___x_43_;
goto v___jp_31_;
}
}
v___jp_31_:
{
lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_33_ = lean_nat_add(v___x_30_, v___y_32_);
lean_dec(v___x_30_);
v___x_34_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_34_, 0, v___x_33_);
return v___x_34_;
}
v___jp_35_:
{
lean_object* v___x_36_; 
v___x_36_ = lean_unsigned_to_nat(1000000u);
v___y_32_ = v___x_36_;
goto v___jp_31_;
}
}
}
LEAN_EXPORT lean_object* l_round___boxed(lean_object* v_i_44_, lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_round(v_i_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg(lean_object* v_range_47_, lean_object* v_b_48_, lean_object* v_i_49_){
_start:
{
lean_object* v_stop_51_; lean_object* v_step_52_; uint8_t v___x_53_; 
v_stop_51_ = lean_ctor_get(v_range_47_, 1);
v_step_52_ = lean_ctor_get(v_range_47_, 2);
v___x_53_ = lean_nat_dec_lt(v_i_49_, v_stop_51_);
if (v___x_53_ == 0)
{
lean_object* v___x_54_; 
lean_dec(v_i_49_);
v___x_54_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_54_, 0, v_b_48_);
return v___x_54_;
}
else
{
lean_object* v___x_55_; lean_object* v_a_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
lean_inc(v_i_49_);
v___x_55_ = l_round(v_i_49_);
v_a_56_ = lean_ctor_get(v___x_55_, 0);
lean_inc(v_a_56_);
lean_dec_ref(v___x_55_);
v___x_57_ = lean_nat_add(v_b_48_, v_a_56_);
lean_dec(v_a_56_);
lean_dec(v_b_48_);
v___x_58_ = lean_nat_add(v_i_49_, v_step_52_);
lean_dec(v_i_49_);
v_b_48_ = v___x_57_;
v_i_49_ = v___x_58_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg___boxed(lean_object* v_range_60_, lean_object* v_b_61_, lean_object* v_i_62_, lean_object* v___y_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg(v_range_60_, v_b_61_, v_i_62_);
lean_dec_ref(v_range_60_);
return v_res_64_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(lean_object* v_s_65_){
_start:
{
lean_object* v___x_67_; lean_object* v_putStr_68_; lean_object* v___x_69_; 
v___x_67_ = lean_get_stdout();
v_putStr_68_ = lean_ctor_get(v___x_67_, 4);
lean_inc_ref(v_putStr_68_);
lean_dec_ref(v___x_67_);
v___x_69_ = lean_apply_2(v_putStr_68_, v_s_65_, lean_box(0));
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1___boxed(lean_object* v_s_70_, lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v_s_70_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1(lean_object* v_s_73_){
_start:
{
uint32_t v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_75_ = 10;
v___x_76_ = lean_string_push(v_s_73_, v___x_75_);
v___x_77_ = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v___x_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1___boxed(lean_object* v_s_78_, lean_object* v_a_79_){
_start:
{
lean_object* v_res_80_; 
v_res_80_ = l_IO_println___at___00main_spec__1(v_s_78_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_83_){
_start:
{
lean_object* v___y_86_; lean_object* v___x_102_; 
v___x_102_ = l_List_head_x3f___redArg(v_args_83_);
lean_dec(v_args_83_);
if (lean_obj_tag(v___x_102_) == 0)
{
goto v___jp_100_;
}
else
{
lean_object* v_val_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
v_val_103_ = lean_ctor_get(v___x_102_, 0);
lean_inc(v_val_103_);
lean_dec_ref_known(v___x_102_, 1);
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = lean_string_utf8_byte_size(v_val_103_);
v___x_106_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_106_, 0, v_val_103_);
lean_ctor_set(v___x_106_, 1, v___x_104_);
lean_ctor_set(v___x_106_, 2, v___x_105_);
v___x_107_ = l_String_Slice_toNat_x3f(v___x_106_);
lean_dec_ref_known(v___x_106_, 3);
if (lean_obj_tag(v___x_107_) == 0)
{
goto v___jp_100_;
}
else
{
lean_object* v_val_108_; 
v_val_108_ = lean_ctor_get(v___x_107_, 0);
lean_inc(v_val_108_);
lean_dec_ref_known(v___x_107_, 1);
v___y_86_ = v_val_108_;
goto v___jp_85_;
}
}
v___jp_85_:
{
lean_object* v_total_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v_a_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v_total_87_ = lean_unsigned_to_nat(0u);
v___x_88_ = lean_unsigned_to_nat(1u);
lean_inc(v___y_86_);
v___x_89_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_89_, 0, v_total_87_);
lean_ctor_set(v___x_89_, 1, v___y_86_);
lean_ctor_set(v___x_89_, 2, v___x_88_);
v___x_90_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg(v___x_89_, v_total_87_, v_total_87_);
lean_dec_ref_known(v___x_89_, 3);
v_a_91_ = lean_ctor_get(v___x_90_, 0);
lean_inc(v_a_91_);
lean_dec_ref(v___x_90_);
v___x_92_ = ((lean_object*)(l_main___closed__0));
v___x_93_ = l_Nat_reprFast(v___y_86_);
v___x_94_ = lean_string_append(v___x_92_, v___x_93_);
lean_dec_ref(v___x_93_);
v___x_95_ = ((lean_object*)(l_main___closed__1));
v___x_96_ = lean_string_append(v___x_94_, v___x_95_);
v___x_97_ = l_Nat_reprFast(v_a_91_);
v___x_98_ = lean_string_append(v___x_96_, v___x_97_);
lean_dec_ref(v___x_97_);
v___x_99_ = l_IO_println___at___00main_spec__1(v___x_98_);
return v___x_99_;
}
v___jp_100_:
{
lean_object* v___x_101_; 
v___x_101_ = lean_unsigned_to_nat(200000u);
v___y_86_ = v___x_101_;
goto v___jp_85_;
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_109_, lean_object* v_a_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = _lean_main(v_args_109_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0(lean_object* v_range_112_, lean_object* v_b_113_, lean_object* v_i_114_, lean_object* v_hs_115_, lean_object* v_hl_116_){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg(v_range_112_, v_b_113_, v_i_114_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___boxed(lean_object* v_range_119_, lean_object* v_b_120_, lean_object* v_i_121_, lean_object* v_hs_122_, lean_object* v_hl_123_, lean_object* v___y_124_){
_start:
{
lean_object* v_res_125_; 
v_res_125_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0(v_range_119_, v_b_120_, v_i_121_, v_hs_122_, v_hl_123_);
lean_dec_ref(v_range_119_);
return v_res_125_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_OwnInc(uint8_t builtin) {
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
l_mk___closed__1___boxed__const__1 = _init_l_mk___closed__1___boxed__const__1();
lean_mark_persistent(l_mk___closed__1___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
char ** lean_setup_args(int argc, char ** argv);
#if defined(WIN32) || defined(_WIN32)
#include <windows.h>
#endif
lean_object* run_main(int argc, char ** argv) {
    lean_object* in = lean_box(0);
    int i = argc;
    while (i > 1) {
      lean_object* n;
      i--;
      n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); lean_ctor_set(n, 1, in);
      in = n;
    }
    return _lean_main(in);
}
int main(int argc, char ** argv) {
#if defined(WIN32) || defined(_WIN32)
  SetErrorMode(SEM_FAILCRITICALERRORS);
  SetConsoleOutputCP(CP_UTF8);
#endif
  lean_object* res;
  argv = lean_setup_args(argc, argv);
  res = initialize_OwnInc(1 /* builtin */);
  lean_io_mark_end_initialization();
  if (lean_io_result_is_ok(res)) {
    lean_dec_ref(res);
    lean_init_task_manager();
    res = lean_run_main(&run_main, argc, argv);
  }
  lean_finalize_task_manager();
  if (lean_io_result_is_ok(res)) {
    int ret = 0;
    lean_dec_ref(res);
    return ret;
  } else {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    return 1;
  }
}
#ifdef __cplusplus
}
#endif
