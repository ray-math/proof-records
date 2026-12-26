import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range874Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range874Table : List Erdos1011PriceWitness := [
  ⟨874, 2, 8, 4, 46⟩,
  ⟨874, 8, 8, 4, 46⟩,
  ⟨874, 10, 8, 6, 76⟩,
  ⟨874, 32, 8, 6, 48⟩,
  ⟨874, 34, 8, 6, 78⟩,
  ⟨874, 40, 8, 6, 80⟩,
  ⟨874, 42, 6, 6, 96⟩,
  ⟨874, 64, 8, 6, 48⟩,
  ⟨874, 66, 8, 6, 80⟩,
  ⟨874, 72, 8, 6, 78⟩,
  ⟨874, 74, 6, 6, 96⟩,
  ⟨874, 256, 8, 8, 48⟩,
  ⟨874, 258, 6, 8, 76⟩,
  ⟨874, 264, 6, 8, 76⟩,
  ⟨874, 266, 6, 8, 90⟩,
  ⟨874, 288, 6, 8, 74⟩,
  ⟨874, 290, 6, 8, 88⟩,
  ⟨874, 296, 6, 8, 88⟩,
  ⟨874, 298, 6, 8, 90⟩,
  ⟨874, 320, 6, 8, 74⟩,
  ⟨874, 322, 6, 8, 88⟩,
  ⟨874, 328, 6, 8, 88⟩,
  ⟨874, 330, 6, 8, 90⟩,
  ⟨874, 512, 8, 8, 48⟩,
  ⟨874, 514, 6, 8, 76⟩,
  ⟨874, 520, 6, 8, 76⟩,
  ⟨874, 522, 6, 8, 90⟩,
  ⟨874, 544, 6, 8, 74⟩,
  ⟨874, 546, 6, 8, 88⟩,
  ⟨874, 552, 6, 8, 88⟩,
  ⟨874, 554, 6, 8, 90⟩,
  ⟨874, 576, 6, 8, 74⟩,
  ⟨874, 578, 6, 8, 88⟩,
  ⟨874, 584, 6, 8, 88⟩,
  ⟨874, 586, 6, 8, 90⟩,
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

theorem erdos1011PriceS10A4L7Range874Keys : erdos1011PriceS10A4L7Range874Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range874Domain 874 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range874Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range874Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range874 {R J : Nat}
    (hR : 874 ≤ R ∧ R < 875) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range874Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range874Keys erdos1011PriceS10A4L7Range874Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range874
