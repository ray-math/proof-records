import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range317Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range317Table : List Erdos1011PriceWitness := [
  ⟨317, 1, 8, 4, 52⟩,
  ⟨317, 4, 8, 6, 54⟩,
  ⟨317, 5, 8, 6, 86⟩,
  ⟨317, 8, 8, 8, 54⟩,
  ⟨317, 9, 8, 8, 86⟩,
  ⟨317, 16, 8, 8, 54⟩,
  ⟨317, 17, 8, 8, 86⟩,
  ⟨317, 20, 8, 8, 88⟩,
  ⟨317, 21, 8, 8, 106⟩,
  ⟨317, 32, 8, 6, 54⟩,
  ⟨317, 33, 8, 6, 86⟩,
  ⟨317, 36, 8, 8, 86⟩,
  ⟨317, 37, 8, 8, 104⟩,
  ⟨317, 40, 8, 8, 88⟩,
  ⟨317, 41, 8, 8, 106⟩,
  ⟨317, 256, 8, 8, 54⟩,
  ⟨317, 257, 8, 8, 86⟩,
  ⟨317, 260, 8, 8, 88⟩,
  ⟨317, 261, 8, 8, 106⟩,
  ⟨317, 264, 6, 10, 84⟩,
  ⟨317, 265, 6, 10, 100⟩,
  ⟨317, 272, 6, 10, 84⟩,
  ⟨317, 273, 6, 10, 100⟩,
  ⟨317, 276, 6, 10, 98⟩,
  ⟨317, 277, 6, 10, 102⟩,
  ⟨317, 288, 8, 8, 88⟩,
  ⟨317, 289, 8, 8, 106⟩,
  ⟨317, 292, 8, 10, 106⟩,
  ⟨317, 293, 8, 10, 108⟩,
  ⟨317, 296, 6, 10, 98⟩,
  ⟨317, 297, 6, 10, 102⟩,
  ⟨318, 2, 8, 6, 48⟩,
  ⟨318, 4, 8, 8, 48⟩,
  ⟨318, 8, 8, 8, 48⟩,
  ⟨318, 10, 6, 8, 80⟩,
  ⟨318, 16, 8, 8, 48⟩,
  ⟨318, 18, 6, 8, 80⟩,
  ⟨318, 20, 6, 8, 80⟩,
  ⟨318, 32, 8, 6, 48⟩,
  ⟨318, 34, 6, 8, 80⟩,
  ⟨318, 36, 6, 8, 80⟩,
  ⟨318, 40, 6, 8, 80⟩,
  ⟨318, 42, 6, 8, 96⟩,
  ⟨318, 256, 8, 8, 48⟩,
  ⟨318, 258, 6, 8, 80⟩,
  ⟨318, 260, 6, 8, 80⟩,
  ⟨318, 264, 6, 8, 80⟩,
  ⟨318, 266, 6, 10, 94⟩,
  ⟨318, 272, 6, 8, 80⟩,
  ⟨318, 274, 6, 10, 94⟩,
  ⟨318, 276, 6, 10, 92⟩,
  ⟨318, 288, 6, 8, 80⟩,
  ⟨318, 290, 6, 8, 96⟩,
  ⟨318, 292, 6, 10, 94⟩,
  ⟨318, 296, 6, 10, 94⟩,
  ⟨318, 298, 6, 10, 96⟩]

theorem erdos1011PriceS10A5L7Range317Keys : erdos1011PriceS10A5L7Range317Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range317Domain 317 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range317Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range317Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range317 {R J : Nat}
    (hR : 317 ≤ R ∧ R < 319) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range317Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range317Keys erdos1011PriceS10A5L7Range317Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range317
