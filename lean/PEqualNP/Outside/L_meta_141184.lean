import PEqualNP.Defs

/- A circuit of 4 gates found by SAT search; the kernel evaluates it on all 64 inputs. -/
namespace L_meta_141184_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witnessCirc : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 8]⟩], 9⟩

set_option maxRecDepth 100000 in
theorem evalAll : ∀ x : Fin 6 → Bool, witnessCirc.eval (List.ofFn x) =
    (fun x : Fin 6 → Bool => (18446744043644780536 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

theorem fan : FanInTwo witnessCirc := by
  simp [FanInTwo, witnessCirc]

theorem size : witnessCirc.size ≤ 4 := by
  decide

end L_meta_141184_aux

theorem PEqualNP.Outside.L_meta_141184 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744043644780536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨L_meta_141184_aux.witnessCirc, L_meta_141184_aux.fan, L_meta_141184_aux.size, L_meta_141184_aux.evalAll⟩
