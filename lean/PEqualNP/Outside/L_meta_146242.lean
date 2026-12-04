import PEqualNP.Defs

/- A circuit of 6 gates found by SAT search; the kernel evaluates it on all 64 inputs. -/
namespace L_meta_146242_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witnessCirc : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [6, 10]⟩], 11⟩

set_option maxRecDepth 100000 in
theorem evalAll : ∀ x : Fin 6 → Bool, witnessCirc.eval (List.ofFn x) =
    (fun x : Fin 6 → Bool => (13310591803284060408 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

theorem fan : FanInTwo witnessCirc := by
  simp [FanInTwo, witnessCirc]

theorem size : witnessCirc.size ≤ 6 := by
  decide

end L_meta_146242_aux

theorem PEqualNP.Outside.L_meta_146242 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13310591803284060408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨L_meta_146242_aux.witnessCirc, L_meta_146242_aux.fan, L_meta_146242_aux.size, L_meta_146242_aux.evalAll⟩
