import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range873Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range873Table : List Erdos1011PriceWitness := [
  ⟨873, 1, 6, 6, 42⟩,
  ⟨873, 8, 6, 4, 42⟩,
  ⟨873, 9, 6, 6, 66⟩,
  ⟨873, 32, 6, 6, 42⟩,
  ⟨873, 33, 6, 6, 68⟩,
  ⟨873, 40, 6, 6, 68⟩,
  ⟨873, 41, 6, 8, 82⟩,
  ⟨873, 64, 6, 6, 42⟩,
  ⟨873, 65, 6, 6, 68⟩,
  ⟨873, 72, 6, 6, 66⟩,
  ⟨873, 73, 6, 6, 80⟩,
  ⟨873, 256, 6, 6, 42⟩,
  ⟨873, 264, 6, 6, 66⟩,
  ⟨873, 288, 6, 6, 66⟩,
  ⟨873, 296, 6, 6, 82⟩,
  ⟨873, 320, 6, 6, 70⟩,
  ⟨873, 328, 6, 6, 84⟩,
  ⟨873, 512, 6, 8, 40⟩,
  ⟨873, 513, 4, 8, 62⟩,
  ⟨873, 520, 6, 8, 66⟩,
  ⟨873, 521, 4, 8, 72⟩,
  ⟨873, 544, 6, 8, 66⟩,
  ⟨873, 545, 4, 8, 70⟩,
  ⟨873, 552, 4, 8, 78⟩,
  ⟨873, 553, 4, 8, 72⟩,
  ⟨873, 576, 6, 8, 66⟩,
  ⟨873, 577, 4, 8, 70⟩,
  ⟨873, 584, 4, 8, 78⟩,
  ⟨873, 585, 4, 8, 72⟩,
  ⟨873, 768, 6, 8, 66⟩,
  ⟨873, 776, 4, 8, 78⟩,
  ⟨873, 800, 4, 8, 76⟩,
  ⟨873, 808, 4, 8, 78⟩,
  ⟨873, 832, 4, 8, 76⟩,
  ⟨873, 840, 4, 8, 78⟩,
  ⟨874, 2, 8, 4, 46⟩,
  ⟨874, 8, 8, 4, 46⟩,
  ⟨874, 10, 6, 6, 72⟩,
  ⟨874, 32, 6, 6, 48⟩,
  ⟨874, 34, 6, 6, 72⟩,
  ⟨874, 40, 6, 6, 74⟩,
  ⟨874, 42, 6, 6, 88⟩,
  ⟨874, 64, 6, 6, 48⟩,
  ⟨874, 66, 6, 6, 72⟩,
  ⟨874, 72, 6, 6, 72⟩,
  ⟨874, 74, 6, 6, 84⟩,
  ⟨874, 256, 8, 4, 46⟩,
  ⟨874, 258, 6, 6, 72⟩,
  ⟨874, 264, 6, 4, 72⟩,
  ⟨874, 266, 6, 6, 84⟩,
  ⟨874, 288, 6, 6, 72⟩,
  ⟨874, 290, 6, 6, 84⟩,
  ⟨874, 296, 6, 6, 86⟩,
  ⟨874, 298, 6, 6, 90⟩,
  ⟨874, 320, 6, 6, 74⟩,
  ⟨874, 322, 6, 6, 88⟩,
  ⟨874, 328, 6, 6, 86⟩,
  ⟨874, 330, 6, 6, 90⟩,
  ⟨874, 512, 6, 8, 42⟩,
  ⟨874, 514, 6, 8, 68⟩,
  ⟨874, 520, 6, 8, 68⟩,
  ⟨874, 522, 4, 8, 82⟩,
  ⟨874, 544, 4, 8, 64⟩,
  ⟨874, 546, 4, 8, 74⟩,
  ⟨874, 552, 4, 8, 74⟩,
  ⟨874, 554, 4, 8, 76⟩,
  ⟨874, 576, 4, 8, 64⟩,
  ⟨874, 578, 4, 8, 74⟩,
  ⟨874, 584, 4, 8, 74⟩,
  ⟨874, 586, 4, 8, 76⟩,
  ⟨874, 768, 6, 8, 68⟩,
  ⟨874, 770, 4, 8, 82⟩,
  ⟨874, 776, 4, 8, 82⟩,
  ⟨874, 778, 4, 8, 84⟩,
  ⟨874, 800, 4, 8, 74⟩,
  ⟨874, 802, 4, 8, 76⟩,
  ⟨874, 808, 4, 8, 76⟩,
  ⟨874, 832, 4, 8, 74⟩,
  ⟨874, 834, 4, 8, 76⟩,
  ⟨874, 840, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L9Range873Keys : erdos1011PriceS10A4L9Range873Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range873Domain 873 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range873Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range873Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range873 {R J : Nat}
    (hR : 873 ≤ R ∧ R < 875) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range873Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range873Keys erdos1011PriceS10A4L9Range873Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range873
