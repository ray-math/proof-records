import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range858Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range858Table : List Erdos1011PriceWitness := [
  ⟨858, 2, 8, 4, 46⟩,
  ⟨858, 8, 8, 6, 48⟩,
  ⟨858, 10, 8, 6, 80⟩,
  ⟨858, 16, 8, 6, 48⟩,
  ⟨858, 18, 8, 6, 80⟩,
  ⟨858, 64, 8, 8, 48⟩,
  ⟨858, 66, 8, 8, 80⟩,
  ⟨858, 72, 8, 8, 80⟩,
  ⟨858, 74, 6, 8, 96⟩,
  ⟨858, 80, 8, 8, 80⟩,
  ⟨858, 82, 6, 8, 96⟩,
  ⟨858, 256, 8, 8, 48⟩,
  ⟨858, 258, 8, 8, 80⟩,
  ⟨858, 264, 8, 8, 80⟩,
  ⟨858, 266, 6, 8, 96⟩,
  ⟨858, 272, 8, 8, 80⟩,
  ⟨858, 274, 6, 8, 96⟩,
  ⟨858, 320, 6, 8, 76⟩,
  ⟨858, 322, 6, 8, 90⟩,
  ⟨858, 328, 6, 8, 88⟩,
  ⟨858, 330, 6, 8, 90⟩,
  ⟨858, 336, 6, 8, 88⟩,
  ⟨858, 338, 6, 8, 90⟩,
  ⟨858, 512, 8, 8, 48⟩,
  ⟨858, 514, 8, 8, 80⟩,
  ⟨858, 520, 8, 8, 80⟩,
  ⟨858, 522, 6, 8, 96⟩,
  ⟨858, 528, 8, 8, 80⟩,
  ⟨858, 530, 6, 8, 96⟩,
  ⟨858, 576, 6, 8, 76⟩,
  ⟨858, 578, 6, 8, 90⟩,
  ⟨858, 584, 6, 8, 88⟩,
  ⟨858, 586, 6, 8, 90⟩,
  ⟨858, 592, 6, 8, 88⟩,
  ⟨858, 594, 6, 8, 90⟩,
  ⟨858, 768, 6, 8, 76⟩,
  ⟨858, 770, 6, 8, 90⟩,
  ⟨858, 776, 6, 8, 88⟩,
  ⟨858, 778, 6, 8, 90⟩,
  ⟨858, 784, 6, 8, 88⟩,
  ⟨858, 786, 6, 8, 90⟩,
  ⟨858, 832, 4, 8, 82⟩,
  ⟨858, 834, 4, 8, 84⟩,
  ⟨858, 840, 4, 8, 76⟩,
  ⟨858, 848, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range858Keys : erdos1011PriceS10A4L5Range858Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range858Domain 858 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range858Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range858Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range858 {R J : Nat}
    (hR : 858 ≤ R ∧ R < 859) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range858Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range858Keys erdos1011PriceS10A4L5Range858Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range858
