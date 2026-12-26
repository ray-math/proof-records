import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range890Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range890Table : List Erdos1011PriceWitness := [
  ⟨890, 2, 6, 2, 46⟩,
  ⟨890, 8, 6, 4, 48⟩,
  ⟨890, 10, 6, 4, 78⟩,
  ⟨890, 16, 6, 6, 48⟩,
  ⟨890, 18, 5, 6, 78⟩,
  ⟨890, 32, 6, 6, 48⟩,
  ⟨890, 34, 5, 6, 78⟩,
  ⟨890, 40, 5, 6, 79⟩,
  ⟨890, 42, 4, 6, 96⟩,
  ⟨890, 64, 6, 4, 48⟩,
  ⟨890, 66, 6, 4, 76⟩,
  ⟨890, 72, 6, 6, 78⟩,
  ⟨890, 74, 5, 6, 96⟩,
  ⟨890, 80, 5, 6, 79⟩,
  ⟨890, 82, 4, 6, 94⟩,
  ⟨890, 256, 6, 2, 46⟩,
  ⟨890, 258, 6, 4, 74⟩,
  ⟨890, 264, 6, 4, 76⟩,
  ⟨890, 266, 6, 4, 96⟩,
  ⟨890, 272, 5, 6, 78⟩,
  ⟨890, 274, 4, 6, 94⟩,
  ⟨890, 288, 5, 6, 78⟩,
  ⟨890, 290, 4, 6, 94⟩,
  ⟨890, 296, 4, 6, 94⟩,
  ⟨890, 298, 4, 6, 104⟩,
  ⟨890, 320, 6, 4, 78⟩,
  ⟨890, 322, 6, 4, 96⟩,
  ⟨890, 328, 5, 6, 96⟩,
  ⟨890, 330, 5, 6, 104⟩,
  ⟨890, 336, 4, 6, 96⟩,
  ⟨890, 338, 4, 6, 104⟩,
  ⟨890, 512, 6, 6, 48⟩,
  ⟨890, 514, 4, 6, 78⟩,
  ⟨890, 520, 4, 6, 78⟩,
  ⟨890, 522, 4, 6, 94⟩,
  ⟨890, 528, 4, 8, 72⟩,
  ⟨890, 530, 4, 8, 88⟩,
  ⟨890, 544, 4, 8, 72⟩,
  ⟨890, 546, 4, 8, 88⟩,
  ⟨890, 552, 4, 8, 88⟩,
  ⟨890, 554, 4, 8, 98⟩,
  ⟨890, 576, 4, 6, 78⟩,
  ⟨890, 578, 4, 6, 92⟩,
  ⟨890, 584, 4, 8, 92⟩,
  ⟨890, 586, 4, 8, 100⟩,
  ⟨890, 592, 4, 8, 88⟩,
  ⟨890, 594, 4, 8, 96⟩,
  ⟨890, 768, 4, 6, 78⟩,
  ⟨890, 770, 4, 6, 92⟩,
  ⟨890, 776, 4, 6, 92⟩,
  ⟨890, 778, 4, 6, 102⟩,
  ⟨890, 784, 4, 8, 88⟩,
  ⟨890, 786, 4, 8, 96⟩,
  ⟨890, 800, 4, 8, 88⟩,
  ⟨890, 802, 4, 8, 96⟩,
  ⟨890, 808, 4, 8, 96⟩,
  ⟨890, 810, 4, 8, 100⟩,
  ⟨890, 832, 4, 6, 94⟩,
  ⟨890, 834, 4, 6, 102⟩,
  ⟨890, 840, 4, 8, 100⟩,
  ⟨890, 842, 4, 8, 102⟩,
  ⟨890, 848, 4, 8, 98⟩,
  ⟨890, 850, 4, 8, 100⟩]

theorem erdos1011PriceS10A5L9Range890Keys : erdos1011PriceS10A5L9Range890Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range890Domain 890 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range890Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range890Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range890 {R J : Nat}
    (hR : 890 ≤ R ∧ R < 891) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range890Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range890Keys erdos1011PriceS10A5L9Range890Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range890
