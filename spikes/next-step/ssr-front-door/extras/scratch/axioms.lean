import LeanUI.Proofs.Ssr
import LeanUI.Proofs.SsrExample
import LeanUI.Proofs.BootJson
import LeanUI.Proofs.Url
open LeanUI.Proofs
#print axioms Ssr.tokenize_render
#print axioms Ssr.run_render
#print axioms SsrExample.attack_tokens
#print axioms RenderSpec.render_elem
#print axioms RenderSpec.renderInto_toList
#print axioms Escape.escapeHtml_toList
#print axioms Escape.escapeHtml_no_lt
#print axioms Escape.escapeHtml_attr_no_quote
#print axioms BootJson.jsonString_scriptSafe
#print axioms BootJson.unjson_jsonString
#print axioms Url.segments_good
#print axioms Url.rest_good
#check @Ssr.tokenize_render
#check @RenderSpec.render_elem
#check @BootJson.jsonString_scriptSafe
#check @BootJson.unjson_jsonString
#check @Url.rest_good
