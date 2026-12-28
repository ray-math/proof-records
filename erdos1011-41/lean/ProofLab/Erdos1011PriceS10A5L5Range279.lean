import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range279Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range279Table : List Erdos1011PriceWitness := [
  ⟨279, 1, 10, 10, 50⟩,
  ⟨279, 2, 10, 10, 50⟩,
  ⟨279, 4, 10, 8, 50⟩,
  ⟨279, 5, 10, 10, 80⟩,
  ⟨279, 16, 10, 8, 50⟩,
  ⟨279, 18, 10, 10, 80⟩,
  ⟨279, 20, 10, 10, 80⟩,
  ⟨279, 256, 10, 10, 50⟩,
  ⟨279, 257, 10, 10, 80⟩,
  ⟨279, 258, 10, 10, 80⟩,
  ⟨279, 260, 10, 10, 80⟩,
  ⟨279, 261, 8, 10, 90⟩,
  ⟨279, 272, 10, 10, 80⟩,
  ⟨279, 274, 8, 10, 90⟩,
  ⟨279, 276, 10, 10, 90⟩,
  ⟨280, 8, 10, 10, 30⟩,
  ⟨280, 16, 10, 10, 30⟩,
  ⟨280, 256, 10, 10, 30⟩,
  ⟨280, 264, 10, 10, 40⟩,
  ⟨280, 272, 10, 10, 40⟩,
  ⟨281, 1, 10, 10, 40⟩,
  ⟨281, 8, 10, 10, 40⟩,
  ⟨281, 9, 10, 10, 60⟩,
  ⟨281, 16, 10, 10, 40⟩,
  ⟨281, 256, 10, 10, 40⟩,
  ⟨281, 257, 10, 10, 60⟩,
  ⟨281, 264, 10, 10, 60⟩,
  ⟨281, 265, 10, 10, 60⟩,
  ⟨281, 272, 10, 10, 60⟩,
  ⟨282, 2, 10, 8, 40⟩,
  ⟨282, 8, 10, 10, 40⟩,
  ⟨282, 10, 10, 10, 60⟩,
  ⟨282, 16, 10, 10, 40⟩,
  ⟨282, 18, 10, 10, 60⟩,
  ⟨282, 256, 10, 10, 40⟩,
  ⟨282, 258, 10, 10, 60⟩,
  ⟨282, 264, 10, 10, 60⟩,
  ⟨282, 266, 10, 10, 60⟩,
  ⟨282, 272, 10, 10, 60⟩,
  ⟨282, 274, 10, 10, 60⟩,
  ⟨283, 1, 10, 10, 50⟩,
  ⟨283, 2, 10, 8, 50⟩,
  ⟨283, 8, 10, 8, 50⟩,
  ⟨283, 9, 10, 10, 80⟩,
  ⟨283, 10, 10, 10, 80⟩,
  ⟨283, 16, 10, 10, 50⟩,
  ⟨283, 18, 10, 10, 80⟩,
  ⟨283, 256, 10, 10, 50⟩,
  ⟨283, 257, 10, 10, 80⟩,
  ⟨283, 258, 10, 10, 80⟩,
  ⟨283, 264, 10, 10, 80⟩,
  ⟨283, 265, 8, 10, 90⟩,
  ⟨283, 266, 10, 10, 90⟩,
  ⟨283, 272, 10, 10, 80⟩,
  ⟨283, 274, 8, 10, 90⟩,
  ⟨284, 4, 10, 10, 40⟩,
  ⟨284, 8, 10, 10, 40⟩,
  ⟨284, 16, 10, 10, 40⟩,
  ⟨284, 20, 10, 10, 60⟩,
  ⟨284, 256, 10, 10, 40⟩,
  ⟨284, 260, 10, 10, 60⟩,
  ⟨284, 264, 10, 10, 60⟩,
  ⟨284, 272, 10, 10, 60⟩,
  ⟨284, 276, 10, 10, 60⟩,
  ⟨285, 1, 10, 8, 50⟩,
  ⟨285, 4, 10, 8, 50⟩,
  ⟨285, 5, 10, 10, 80⟩,
  ⟨285, 8, 10, 10, 50⟩,
  ⟨285, 9, 10, 10, 80⟩,
  ⟨285, 16, 10, 10, 50⟩,
  ⟨285, 20, 10, 10, 80⟩,
  ⟨285, 256, 10, 10, 50⟩,
  ⟨285, 257, 10, 10, 80⟩,
  ⟨285, 260, 10, 10, 80⟩,
  ⟨285, 261, 10, 10, 90⟩,
  ⟨285, 264, 10, 10, 80⟩,
  ⟨285, 265, 8, 10, 90⟩,
  ⟨285, 272, 10, 10, 80⟩,
  ⟨285, 276, 8, 10, 90⟩]

theorem erdos1011PriceS10A5L5Range279Keys : erdos1011PriceS10A5L5Range279Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range279Domain 279 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range279Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range279Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range279 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 286) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range279Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range279Keys erdos1011PriceS10A5L5Range279Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range279
