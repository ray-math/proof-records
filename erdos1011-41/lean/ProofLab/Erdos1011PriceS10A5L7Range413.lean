import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range413Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range413Table : List Erdos1011PriceWitness := [
  ⟨413, 1, 8, 4, 46⟩,
  ⟨413, 4, 8, 6, 46⟩,
  ⟨413, 5, 6, 6, 76⟩,
  ⟨413, 8, 6, 8, 48⟩,
  ⟨413, 9, 6, 8, 74⟩,
  ⟨413, 16, 8, 6, 48⟩,
  ⟨413, 17, 6, 6, 74⟩,
  ⟨413, 20, 6, 6, 76⟩,
  ⟨413, 21, 6, 8, 90⟩,
  ⟨413, 128, 6, 8, 48⟩,
  ⟨413, 129, 6, 8, 74⟩,
  ⟨413, 132, 6, 8, 74⟩,
  ⟨413, 133, 6, 8, 90⟩,
  ⟨413, 136, 6, 8, 74⟩,
  ⟨413, 137, 6, 8, 90⟩,
  ⟨413, 144, 6, 8, 74⟩,
  ⟨413, 145, 6, 8, 88⟩,
  ⟨413, 148, 6, 8, 90⟩,
  ⟨413, 149, 6, 8, 96⟩,
  ⟨413, 256, 6, 8, 48⟩,
  ⟨413, 257, 6, 8, 74⟩,
  ⟨413, 260, 6, 8, 74⟩,
  ⟨413, 261, 6, 8, 90⟩,
  ⟨413, 264, 6, 8, 74⟩,
  ⟨413, 265, 6, 8, 90⟩,
  ⟨413, 272, 6, 8, 74⟩,
  ⟨413, 273, 6, 8, 88⟩,
  ⟨413, 276, 6, 8, 90⟩,
  ⟨413, 277, 6, 8, 96⟩,
  ⟨413, 384, 6, 8, 74⟩,
  ⟨413, 385, 6, 8, 90⟩,
  ⟨413, 388, 6, 10, 90⟩,
  ⟨413, 389, 6, 10, 94⟩,
  ⟨413, 392, 4, 10, 82⟩,
  ⟨413, 393, 4, 10, 86⟩,
  ⟨413, 400, 6, 10, 88⟩,
  ⟨413, 401, 6, 10, 92⟩,
  ⟨413, 404, 4, 10, 92⟩,
  ⟨413, 405, 6, 10, 84⟩,
  ⟨414, 2, 6, 6, 44⟩,
  ⟨414, 4, 6, 6, 44⟩,
  ⟨414, 8, 6, 6, 44⟩,
  ⟨414, 10, 6, 8, 70⟩,
  ⟨414, 16, 6, 6, 44⟩,
  ⟨414, 18, 6, 6, 70⟩,
  ⟨414, 20, 6, 8, 70⟩,
  ⟨414, 128, 6, 6, 44⟩,
  ⟨414, 130, 6, 8, 70⟩,
  ⟨414, 132, 6, 8, 70⟩,
  ⟨414, 136, 6, 8, 70⟩,
  ⟨414, 138, 6, 8, 88⟩,
  ⟨414, 144, 6, 8, 70⟩,
  ⟨414, 146, 6, 8, 86⟩,
  ⟨414, 148, 6, 8, 88⟩,
  ⟨414, 256, 6, 6, 44⟩,
  ⟨414, 258, 6, 8, 70⟩,
  ⟨414, 260, 6, 8, 70⟩,
  ⟨414, 264, 6, 8, 70⟩,
  ⟨414, 266, 6, 8, 88⟩,
  ⟨414, 272, 6, 8, 70⟩,
  ⟨414, 274, 6, 8, 86⟩,
  ⟨414, 276, 6, 8, 88⟩,
  ⟨414, 384, 6, 8, 70⟩,
  ⟨414, 386, 6, 8, 88⟩,
  ⟨414, 388, 4, 10, 86⟩,
  ⟨414, 392, 4, 10, 86⟩,
  ⟨414, 394, 4, 10, 88⟩,
  ⟨414, 400, 6, 8, 88⟩,
  ⟨414, 402, 6, 10, 92⟩,
  ⟨414, 404, 4, 10, 88⟩]

theorem erdos1011PriceS10A5L7Range413Keys : erdos1011PriceS10A5L7Range413Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range413Domain 413 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range413Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range413Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range413 {R J : Nat}
    (hR : 413 ≤ R ∧ R < 415) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range413Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range413Keys erdos1011PriceS10A5L7Range413Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range413
