import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range858Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range858Table : List Erdos1011PriceWitness := [
  ⟨858, 2, 8, 4, 46⟩,
  ⟨858, 8, 6, 6, 48⟩,
  ⟨858, 10, 6, 6, 74⟩,
  ⟨858, 16, 6, 6, 48⟩,
  ⟨858, 18, 6, 6, 72⟩,
  ⟨858, 64, 8, 4, 46⟩,
  ⟨858, 66, 6, 4, 72⟩,
  ⟨858, 72, 6, 6, 72⟩,
  ⟨858, 74, 6, 6, 86⟩,
  ⟨858, 80, 6, 6, 74⟩,
  ⟨858, 82, 6, 6, 86⟩,
  ⟨858, 256, 8, 4, 46⟩,
  ⟨858, 258, 6, 6, 72⟩,
  ⟨858, 264, 6, 6, 72⟩,
  ⟨858, 266, 6, 6, 88⟩,
  ⟨858, 272, 6, 6, 72⟩,
  ⟨858, 274, 6, 6, 84⟩,
  ⟨858, 320, 6, 6, 72⟩,
  ⟨858, 322, 6, 6, 84⟩,
  ⟨858, 328, 6, 6, 84⟩,
  ⟨858, 330, 6, 6, 90⟩,
  ⟨858, 336, 6, 6, 88⟩,
  ⟨858, 338, 6, 6, 90⟩,
  ⟨858, 512, 6, 8, 42⟩,
  ⟨858, 514, 6, 8, 68⟩,
  ⟨858, 520, 4, 8, 64⟩,
  ⟨858, 522, 4, 8, 74⟩,
  ⟨858, 528, 4, 8, 64⟩,
  ⟨858, 530, 4, 8, 74⟩,
  ⟨858, 576, 6, 8, 68⟩,
  ⟨858, 578, 4, 8, 82⟩,
  ⟨858, 584, 4, 8, 74⟩,
  ⟨858, 586, 4, 8, 76⟩,
  ⟨858, 592, 4, 8, 74⟩,
  ⟨858, 594, 4, 8, 76⟩,
  ⟨858, 768, 6, 8, 68⟩,
  ⟨858, 770, 4, 8, 82⟩,
  ⟨858, 776, 4, 8, 74⟩,
  ⟨858, 778, 4, 8, 76⟩,
  ⟨858, 784, 4, 8, 74⟩,
  ⟨858, 786, 4, 8, 76⟩,
  ⟨858, 832, 4, 8, 82⟩,
  ⟨858, 834, 4, 8, 84⟩,
  ⟨858, 840, 4, 8, 76⟩,
  ⟨858, 848, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L9Range858Keys : erdos1011PriceS10A4L9Range858Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range858Domain 858 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range858Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range858Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range858 {R J : Nat}
    (hR : 858 ≤ R ∧ R < 859) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range858Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range858Keys erdos1011PriceS10A4L9Range858Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range858
