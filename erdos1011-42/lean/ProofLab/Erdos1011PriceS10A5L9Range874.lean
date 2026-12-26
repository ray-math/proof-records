import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range874Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range874Table : List Erdos1011PriceWitness := [
  ⟨874, 2, 8, 4, 48⟩,
  ⟨874, 8, 8, 4, 48⟩,
  ⟨874, 10, 6, 6, 76⟩,
  ⟨874, 32, 8, 6, 50⟩,
  ⟨874, 34, 6, 6, 76⟩,
  ⟨874, 40, 6, 6, 78⟩,
  ⟨874, 42, 6, 6, 92⟩,
  ⟨874, 64, 8, 6, 50⟩,
  ⟨874, 66, 6, 6, 76⟩,
  ⟨874, 72, 6, 6, 76⟩,
  ⟨874, 74, 6, 6, 88⟩,
  ⟨874, 256, 8, 4, 48⟩,
  ⟨874, 258, 6, 6, 76⟩,
  ⟨874, 264, 6, 4, 76⟩,
  ⟨874, 266, 6, 6, 88⟩,
  ⟨874, 288, 6, 6, 76⟩,
  ⟨874, 290, 6, 6, 88⟩,
  ⟨874, 296, 6, 6, 90⟩,
  ⟨874, 298, 6, 6, 94⟩,
  ⟨874, 320, 6, 6, 78⟩,
  ⟨874, 322, 6, 6, 92⟩,
  ⟨874, 328, 6, 6, 90⟩,
  ⟨874, 330, 6, 6, 94⟩,
  ⟨874, 512, 6, 8, 44⟩,
  ⟨874, 514, 6, 8, 70⟩,
  ⟨874, 520, 6, 8, 70⟩,
  ⟨874, 522, 4, 8, 84⟩,
  ⟨874, 544, 4, 8, 68⟩,
  ⟨874, 546, 4, 8, 78⟩,
  ⟨874, 552, 4, 8, 80⟩,
  ⟨874, 554, 4, 8, 84⟩,
  ⟨874, 576, 4, 8, 68⟩,
  ⟨874, 578, 4, 8, 78⟩,
  ⟨874, 584, 4, 8, 78⟩,
  ⟨874, 586, 4, 8, 80⟩,
  ⟨874, 768, 6, 8, 70⟩,
  ⟨874, 770, 4, 8, 84⟩,
  ⟨874, 776, 4, 8, 84⟩,
  ⟨874, 778, 4, 8, 86⟩,
  ⟨874, 800, 4, 8, 78⟩,
  ⟨874, 802, 4, 8, 80⟩,
  ⟨874, 808, 4, 8, 82⟩,
  ⟨874, 810, 4, 8, 80⟩,
  ⟨874, 832, 4, 8, 80⟩,
  ⟨874, 834, 4, 8, 84⟩,
  ⟨874, 840, 4, 8, 82⟩,
  ⟨874, 842, 4, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range874Keys : erdos1011PriceS10A5L9Range874Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range874Domain 874 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range874Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range874Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range874 {R J : Nat}
    (hR : 874 ≤ R ∧ R < 875) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range874Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range874Keys erdos1011PriceS10A5L9Range874Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range874
