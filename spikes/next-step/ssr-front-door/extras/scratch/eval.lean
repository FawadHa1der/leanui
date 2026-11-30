import LeanUI.Proofs.SsrExample
open LeanUI LeanUI.Proofs LeanUI.Proofs.Tokenizer
#eval SsrExample.attack.render
#eval (Ssr.toks SsrExample.attack).filterMap (fun t => match t with | .start n as => some ("start " ++ String.ofList n ++ " " ++ toString (as.map fun (k, v) => (String.ofList k, String.ofList v))) | .close n => some ("end " ++ String.ofList n) | .comment b => some ("comment " ++ String.ofList b) | _ => none)
#eval String.ofList ((Ssr.toks SsrExample.attack).filterMap (fun t => match t with | .char c => some c | _ => none))
