import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range882Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range882Table : List Erdos1011PriceWitness := [
  ⟨882, 2, 8, 4, 46⟩,
  ⟨882, 16, 8, 4, 46⟩,
  ⟨882, 18, 6, 6, 76⟩,
  ⟨882, 32, 8, 8, 48⟩,
  ⟨882, 34, 6, 8, 76⟩,
  ⟨882, 48, 6, 8, 76⟩,
  ⟨882, 50, 6, 8, 90⟩,
  ⟨882, 64, 8, 8, 48⟩,
  ⟨882, 66, 6, 8, 76⟩,
  ⟨882, 80, 6, 8, 76⟩,
  ⟨882, 82, 6, 8, 90⟩,
  ⟨882, 96, 6, 8, 72⟩,
  ⟨882, 98, 6, 8, 86⟩,
  ⟨882, 112, 6, 8, 86⟩,
  ⟨882, 114, 6, 8, 88⟩,
  ⟨882, 256, 8, 8, 48⟩,
  ⟨882, 258, 6, 8, 76⟩,
  ⟨882, 272, 6, 8, 76⟩,
  ⟨882, 274, 6, 8, 90⟩,
  ⟨882, 288, 6, 8, 72⟩,
  ⟨882, 290, 6, 8, 86⟩,
  ⟨882, 304, 6, 8, 86⟩,
  ⟨882, 306, 6, 8, 88⟩,
  ⟨882, 320, 6, 8, 72⟩,
  ⟨882, 322, 6, 8, 86⟩,
  ⟨882, 336, 6, 8, 86⟩,
  ⟨882, 338, 6, 8, 88⟩,
  ⟨882, 352, 4, 8, 82⟩,
  ⟨882, 354, 4, 8, 84⟩,
  ⟨882, 368, 4, 8, 84⟩,
  ⟨882, 512, 8, 8, 48⟩,
  ⟨882, 514, 6, 8, 76⟩,
  ⟨882, 528, 6, 8, 76⟩,
  ⟨882, 530, 6, 8, 90⟩,
  ⟨882, 544, 6, 8, 72⟩,
  ⟨882, 546, 6, 8, 86⟩,
  ⟨882, 560, 6, 8, 86⟩,
  ⟨882, 562, 6, 8, 88⟩,
  ⟨882, 576, 6, 8, 72⟩,
  ⟨882, 578, 6, 8, 86⟩,
  ⟨882, 592, 6, 8, 86⟩,
  ⟨882, 594, 6, 8, 88⟩,
  ⟨882, 608, 4, 8, 82⟩,
  ⟨882, 610, 4, 8, 84⟩,
  ⟨882, 624, 4, 8, 84⟩,
  ⟨882, 768, 6, 8, 72⟩,
  ⟨882, 770, 6, 8, 86⟩,
  ⟨882, 784, 6, 8, 86⟩,
  ⟨882, 786, 6, 8, 88⟩,
  ⟨882, 800, 4, 8, 82⟩,
  ⟨882, 802, 4, 8, 84⟩,
  ⟨882, 816, 4, 8, 84⟩,
  ⟨882, 832, 4, 8, 82⟩,
  ⟨882, 834, 4, 8, 84⟩,
  ⟨882, 848, 4, 8, 84⟩,
  ⟨882, 864, 2, 8, 66⟩]

theorem erdos1011PriceS10A4L5Range882Keys : erdos1011PriceS10A4L5Range882Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range882Domain 882 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range882Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range882Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range882 {R J : Nat}
    (hR : 882 ≤ R ∧ R < 883) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range882Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range882Keys erdos1011PriceS10A4L5Range882Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range882
