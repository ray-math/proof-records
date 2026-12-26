import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range566Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range566Table : List Erdos1011PriceWitness := [
  ⟨566, 2, 8, 8, 40⟩,
  ⟨566, 4, 8, 8, 40⟩,
  ⟨566, 16, 8, 8, 40⟩,
  ⟨566, 18, 8, 8, 64⟩,
  ⟨566, 20, 8, 8, 64⟩,
  ⟨566, 32, 8, 8, 40⟩,
  ⟨566, 34, 8, 8, 64⟩,
  ⟨566, 36, 8, 8, 64⟩,
  ⟨566, 512, 8, 8, 40⟩,
  ⟨566, 514, 8, 8, 64⟩,
  ⟨566, 516, 8, 8, 64⟩,
  ⟨566, 528, 8, 8, 64⟩,
  ⟨566, 530, 6, 8, 72⟩,
  ⟨566, 532, 8, 8, 72⟩,
  ⟨566, 544, 8, 8, 64⟩,
  ⟨566, 546, 6, 8, 68⟩,
  ⟨566, 548, 6, 8, 72⟩,
  ⟨567, 1, 8, 6, 48⟩,
  ⟨567, 2, 8, 8, 48⟩,
  ⟨567, 4, 8, 6, 48⟩,
  ⟨567, 5, 8, 8, 80⟩,
  ⟨567, 16, 8, 6, 48⟩,
  ⟨567, 17, 8, 8, 80⟩,
  ⟨567, 18, 6, 8, 78⟩,
  ⟨567, 20, 8, 8, 80⟩,
  ⟨567, 21, 6, 8, 96⟩,
  ⟨567, 32, 8, 6, 48⟩,
  ⟨567, 33, 8, 8, 80⟩,
  ⟨567, 34, 6, 8, 78⟩,
  ⟨567, 36, 8, 8, 80⟩,
  ⟨567, 37, 6, 8, 96⟩,
  ⟨567, 512, 8, 8, 48⟩,
  ⟨567, 513, 6, 8, 78⟩,
  ⟨567, 514, 6, 8, 72⟩,
  ⟨567, 516, 6, 8, 78⟩,
  ⟨567, 517, 6, 8, 90⟩,
  ⟨567, 528, 6, 8, 78⟩,
  ⟨567, 529, 6, 8, 90⟩,
  ⟨567, 530, 6, 8, 84⟩,
  ⟨567, 532, 6, 8, 90⟩,
  ⟨567, 533, 6, 8, 90⟩,
  ⟨567, 544, 6, 8, 78⟩,
  ⟨567, 545, 6, 8, 90⟩,
  ⟨567, 546, 6, 8, 84⟩,
  ⟨567, 548, 6, 8, 90⟩,
  ⟨567, 549, 6, 8, 90⟩,
  ⟨568, 8, 8, 8, 32⟩,
  ⟨568, 16, 8, 8, 32⟩,
  ⟨568, 32, 8, 8, 32⟩,
  ⟨568, 40, 8, 8, 48⟩,
  ⟨568, 512, 8, 8, 32⟩,
  ⟨568, 520, 8, 8, 48⟩,
  ⟨568, 528, 8, 8, 48⟩,
  ⟨568, 544, 8, 8, 48⟩,
  ⟨568, 552, 8, 8, 48⟩,
  ⟨569, 1, 8, 6, 40⟩,
  ⟨569, 8, 8, 8, 40⟩,
  ⟨569, 9, 8, 8, 64⟩,
  ⟨569, 16, 8, 8, 40⟩,
  ⟨569, 17, 8, 8, 64⟩,
  ⟨569, 32, 8, 8, 40⟩,
  ⟨569, 33, 8, 8, 64⟩,
  ⟨569, 40, 8, 8, 64⟩,
  ⟨569, 41, 8, 8, 72⟩,
  ⟨569, 512, 8, 8, 40⟩,
  ⟨569, 513, 8, 8, 64⟩,
  ⟨569, 520, 8, 8, 64⟩,
  ⟨569, 521, 8, 8, 72⟩,
  ⟨569, 528, 8, 8, 64⟩,
  ⟨569, 529, 6, 8, 72⟩,
  ⟨569, 544, 8, 8, 64⟩,
  ⟨569, 545, 8, 8, 72⟩,
  ⟨569, 552, 8, 8, 72⟩,
  ⟨569, 553, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range566Keys : erdos1011PriceS10A4L7Range566Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range566Domain 566 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range566Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range566Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range566 {R J : Nat}
    (hR : 566 ≤ R ∧ R < 570) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range566Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range566Keys erdos1011PriceS10A4L7Range566Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range566
