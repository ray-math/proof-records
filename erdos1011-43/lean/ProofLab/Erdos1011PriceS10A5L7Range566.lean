import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range566Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range566Table : List Erdos1011PriceWitness := [
  ⟨566, 2, 8, 8, 48⟩,
  ⟨566, 4, 8, 8, 48⟩,
  ⟨566, 16, 8, 8, 48⟩,
  ⟨566, 18, 8, 8, 74⟩,
  ⟨566, 20, 8, 8, 76⟩,
  ⟨566, 32, 8, 8, 48⟩,
  ⟨566, 34, 8, 10, 72⟩,
  ⟨566, 36, 8, 8, 74⟩,
  ⟨566, 512, 8, 10, 46⟩,
  ⟨566, 514, 8, 10, 70⟩,
  ⟨566, 516, 8, 10, 72⟩,
  ⟨566, 528, 8, 10, 72⟩,
  ⟨566, 530, 8, 10, 80⟩,
  ⟨566, 532, 8, 10, 82⟩,
  ⟨566, 544, 8, 10, 70⟩,
  ⟨566, 546, 6, 10, 74⟩,
  ⟨566, 548, 8, 10, 80⟩,
  ⟨567, 1, 8, 6, 52⟩,
  ⟨567, 2, 8, 8, 52⟩,
  ⟨567, 4, 8, 6, 52⟩,
  ⟨567, 5, 8, 8, 84⟩,
  ⟨567, 16, 8, 6, 52⟩,
  ⟨567, 17, 8, 8, 84⟩,
  ⟨567, 18, 6, 8, 86⟩,
  ⟨567, 20, 8, 8, 86⟩,
  ⟨567, 21, 8, 8, 104⟩,
  ⟨567, 32, 8, 6, 52⟩,
  ⟨567, 33, 8, 8, 86⟩,
  ⟨567, 34, 6, 8, 86⟩,
  ⟨567, 36, 8, 8, 84⟩,
  ⟨567, 37, 8, 8, 104⟩,
  ⟨567, 512, 8, 8, 52⟩,
  ⟨567, 513, 6, 8, 86⟩,
  ⟨567, 514, 6, 10, 76⟩,
  ⟨567, 516, 6, 8, 86⟩,
  ⟨567, 517, 6, 10, 100⟩,
  ⟨567, 528, 6, 8, 86⟩,
  ⟨567, 529, 6, 10, 100⟩,
  ⟨567, 530, 6, 10, 90⟩,
  ⟨567, 532, 6, 10, 100⟩,
  ⟨567, 533, 6, 10, 102⟩,
  ⟨567, 544, 6, 8, 86⟩,
  ⟨567, 545, 6, 10, 100⟩,
  ⟨567, 546, 6, 10, 90⟩,
  ⟨567, 548, 6, 10, 100⟩,
  ⟨567, 549, 6, 10, 102⟩,
  ⟨568, 8, 10, 8, 40⟩,
  ⟨568, 16, 10, 10, 40⟩,
  ⟨568, 32, 10, 8, 40⟩,
  ⟨568, 40, 10, 10, 60⟩,
  ⟨568, 512, 10, 10, 40⟩,
  ⟨568, 520, 8, 10, 60⟩,
  ⟨568, 528, 8, 10, 56⟩,
  ⟨568, 544, 8, 10, 60⟩,
  ⟨568, 552, 8, 10, 60⟩,
  ⟨569, 1, 10, 6, 48⟩,
  ⟨569, 8, 8, 8, 50⟩,
  ⟨569, 9, 8, 8, 74⟩,
  ⟨569, 16, 8, 10, 48⟩,
  ⟨569, 17, 8, 10, 74⟩,
  ⟨569, 32, 10, 8, 48⟩,
  ⟨569, 33, 8, 8, 76⟩,
  ⟨569, 40, 8, 8, 76⟩,
  ⟨569, 41, 8, 10, 86⟩,
  ⟨569, 512, 8, 10, 48⟩,
  ⟨569, 513, 8, 10, 74⟩,
  ⟨569, 520, 8, 10, 72⟩,
  ⟨569, 521, 8, 10, 82⟩,
  ⟨569, 528, 8, 10, 70⟩,
  ⟨569, 529, 8, 10, 80⟩,
  ⟨569, 544, 8, 10, 74⟩,
  ⟨569, 545, 8, 10, 84⟩,
  ⟨569, 552, 8, 10, 82⟩,
  ⟨569, 553, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L7Range566Keys : erdos1011PriceS10A5L7Range566Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range566Domain 566 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range566Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range566Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range566 {R J : Nat}
    (hR : 566 ≤ R ∧ R < 570) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range566Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range566Keys erdos1011PriceS10A5L7Range566Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range566
