import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range340Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range340Table : List Erdos1011PriceWitness := [
  ⟨340, 4, 10, 8, 40⟩,
  ⟨340, 16, 10, 8, 38⟩,
  ⟨340, 20, 10, 8, 60⟩,
  ⟨340, 64, 10, 8, 40⟩,
  ⟨340, 68, 10, 8, 60⟩,
  ⟨340, 80, 10, 8, 60⟩,
  ⟨340, 84, 10, 10, 60⟩,
  ⟨340, 256, 8, 10, 38⟩,
  ⟨340, 260, 8, 10, 54⟩,
  ⟨340, 272, 8, 10, 56⟩,
  ⟨340, 276, 8, 10, 56⟩,
  ⟨340, 320, 8, 10, 54⟩,
  ⟨340, 324, 6, 10, 52⟩,
  ⟨340, 336, 8, 10, 56⟩,
  ⟨340, 340, 0, 10, 40⟩,
  ⟨341, 1, 10, 8, 50⟩,
  ⟨341, 4, 10, 6, 48⟩,
  ⟨341, 5, 8, 8, 80⟩,
  ⟨341, 16, 10, 6, 48⟩,
  ⟨341, 17, 8, 8, 78⟩,
  ⟨341, 20, 10, 8, 76⟩,
  ⟨341, 21, 8, 8, 90⟩,
  ⟨341, 64, 10, 8, 50⟩,
  ⟨341, 68, 8, 8, 78⟩,
  ⟨341, 80, 8, 8, 80⟩,
  ⟨341, 84, 8, 8, 90⟩,
  ⟨341, 256, 8, 10, 46⟩,
  ⟨341, 257, 8, 10, 70⟩,
  ⟨341, 260, 8, 10, 72⟩,
  ⟨341, 261, 6, 10, 80⟩,
  ⟨341, 272, 8, 10, 72⟩,
  ⟨341, 273, 6, 10, 80⟩,
  ⟨341, 276, 8, 10, 82⟩,
  ⟨341, 277, 8, 10, 74⟩,
  ⟨341, 320, 8, 10, 70⟩,
  ⟨341, 324, 6, 10, 80⟩,
  ⟨341, 336, 6, 10, 80⟩,
  ⟨341, 340, 8, 10, 74⟩,
  ⟨342, 2, 10, 8, 50⟩,
  ⟨342, 4, 10, 8, 50⟩,
  ⟨342, 16, 10, 6, 48⟩,
  ⟨342, 18, 8, 8, 78⟩,
  ⟨342, 20, 8, 8, 80⟩,
  ⟨342, 64, 10, 6, 48⟩,
  ⟨342, 66, 8, 8, 80⟩,
  ⟨342, 68, 8, 8, 78⟩,
  ⟨342, 80, 10, 8, 76⟩,
  ⟨342, 82, 8, 8, 90⟩,
  ⟨342, 84, 8, 8, 90⟩,
  ⟨342, 256, 8, 10, 46⟩,
  ⟨342, 258, 8, 10, 70⟩,
  ⟨342, 260, 8, 10, 70⟩,
  ⟨342, 272, 8, 10, 72⟩,
  ⟨342, 274, 6, 10, 80⟩,
  ⟨342, 276, 6, 10, 80⟩,
  ⟨342, 320, 8, 10, 72⟩,
  ⟨342, 322, 6, 10, 80⟩,
  ⟨342, 324, 6, 10, 80⟩,
  ⟨342, 336, 8, 10, 82⟩,
  ⟨342, 338, 8, 10, 74⟩,
  ⟨342, 340, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range340Keys : erdos1011PriceS10A5L7Range340Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range340Domain 340 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range340Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range340Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range340 {R J : Nat}
    (hR : 340 ≤ R ∧ R < 343) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range340Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range340Keys erdos1011PriceS10A5L7Range340Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range340
