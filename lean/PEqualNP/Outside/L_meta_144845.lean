import PEqualNP.Defs

/- A circuit of 6 gates found by SAT search; the kernel evaluates it on all 64 inputs. -/
namespace L_meta_144845_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witnessCirc : Circuit := ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [9, 10]⟩], 11⟩

set_option maxRecDepth 100000 in
theorem evalAll : ∀ x : Fin 6 → Bool, witnessCirc.eval (List.ofFn x) =
    (fun x : Fin 6 → Bool => (17361641480333082864 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

theorem fan : FanInTwo witnessCirc := by
  simp [FanInTwo, witnessCirc]

theorem size : witnessCirc.size ≤ 6 := by
  decide

end L_meta_144845_aux

theorem PEqualNP.Outside.L_meta_144845 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480333082864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨L_meta_144845_aux.witnessCirc, L_meta_144845_aux.fan, L_meta_144845_aux.size, L_meta_144845_aux.evalAll⟩
