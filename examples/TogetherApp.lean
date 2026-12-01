module
public import Together
public import LeanUI.Host.Wasm
-- the wasm entry point (tools/build-app.sh TogetherApp together)
leanui_app Together.program
