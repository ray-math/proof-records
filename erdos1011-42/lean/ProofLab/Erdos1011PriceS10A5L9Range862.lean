import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range862Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range862Table : List Erdos1011PriceWitness := [
  ⟨862, 2, 6, 4, 48⟩,
  ⟨862, 4, 6, 6, 48⟩,
  ⟨862, 8, 6, 6, 48⟩,
  ⟨862, 10, 5, 6, 79⟩,
  ⟨862, 16, 6, 4, 48⟩,
  ⟨862, 18, 6, 6, 78⟩,
  ⟨862, 20, 5, 6, 79⟩,
  ⟨862, 64, 6, 2, 46⟩,
  ⟨862, 66, 6, 4, 76⟩,
  ⟨862, 68, 5, 6, 78⟩,
  ⟨862, 72, 5, 6, 78⟩,
  ⟨862, 74, 4, 6, 94⟩,
  ⟨862, 80, 6, 4, 78⟩,
  ⟨862, 82, 5, 6, 96⟩,
  ⟨862, 84, 4, 6, 96⟩,
  ⟨862, 256, 6, 2, 46⟩,
  ⟨862, 258, 6, 4, 78⟩,
  ⟨862, 260, 5, 6, 78⟩,
  ⟨862, 264, 5, 6, 78⟩,
  ⟨862, 266, 4, 6, 96⟩,
  ⟨862, 272, 6, 4, 76⟩,
  ⟨862, 274, 5, 6, 96⟩,
  ⟨862, 276, 4, 6, 94⟩,
  ⟨862, 320, 6, 4, 74⟩,
  ⟨862, 322, 6, 4, 96⟩,
  ⟨862, 324, 4, 6, 94⟩,
  ⟨862, 328, 4, 6, 94⟩,
  ⟨862, 330, 4, 6, 104⟩,
  ⟨862, 336, 6, 4, 96⟩,
  ⟨862, 338, 5, 6, 104⟩,
  ⟨862, 340, 4, 6, 104⟩,
  ⟨862, 512, 6, 6, 48⟩,
  ⟨862, 514, 4, 6, 78⟩,
  ⟨862, 516, 4, 8, 72⟩,
  ⟨862, 520, 4, 8, 72⟩,
  ⟨862, 522, 4, 8, 88⟩,
  ⟨862, 528, 4, 6, 78⟩,
  ⟨862, 530, 4, 8, 92⟩,
  ⟨862, 532, 4, 8, 88⟩,
  ⟨862, 576, 4, 6, 78⟩,
  ⟨862, 578, 4, 6, 92⟩,
  ⟨862, 580, 4, 8, 88⟩,
  ⟨862, 584, 4, 8, 88⟩,
  ⟨862, 586, 4, 8, 96⟩,
  ⟨862, 592, 4, 6, 94⟩,
  ⟨862, 594, 4, 8, 100⟩,
  ⟨862, 596, 4, 8, 98⟩,
  ⟨862, 768, 4, 6, 78⟩,
  ⟨862, 770, 4, 6, 94⟩,
  ⟨862, 772, 4, 8, 88⟩,
  ⟨862, 776, 4, 8, 88⟩,
  ⟨862, 778, 4, 8, 98⟩,
  ⟨862, 784, 4, 6, 92⟩,
  ⟨862, 786, 4, 8, 100⟩,
  ⟨862, 788, 4, 8, 96⟩,
  ⟨862, 832, 4, 6, 92⟩,
  ⟨862, 834, 4, 6, 102⟩,
  ⟨862, 836, 4, 8, 96⟩,
  ⟨862, 840, 4, 8, 96⟩,
  ⟨862, 842, 4, 8, 100⟩,
  ⟨862, 848, 4, 6, 102⟩,
  ⟨862, 850, 4, 8, 102⟩,
  ⟨862, 852, 4, 8, 100⟩]

theorem erdos1011PriceS10A5L9Range862Keys : erdos1011PriceS10A5L9Range862Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range862Domain 862 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range862Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range862Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range862 {R J : Nat}
    (hR : 862 ≤ R ∧ R < 863) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range862Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range862Keys erdos1011PriceS10A5L9Range862Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range862
