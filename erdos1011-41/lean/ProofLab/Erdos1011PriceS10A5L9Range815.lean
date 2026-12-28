import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range815Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range815Table : List Erdos1011PriceWitness := [
  ⟨815, 1, 6, 6, 42⟩,
  ⟨815, 2, 6, 6, 42⟩,
  ⟨815, 4, 6, 6, 42⟩,
  ⟨815, 5, 4, 6, 66⟩,
  ⟨815, 8, 6, 4, 40⟩,
  ⟨815, 9, 4, 6, 66⟩,
  ⟨815, 10, 4, 6, 66⟩,
  ⟨815, 32, 6, 2, 40⟩,
  ⟨815, 33, 4, 6, 66⟩,
  ⟨815, 34, 4, 6, 66⟩,
  ⟨815, 36, 4, 6, 66⟩,
  ⟨815, 37, 4, 6, 82⟩,
  ⟨815, 40, 4, 4, 68⟩,
  ⟨815, 41, 4, 6, 82⟩,
  ⟨815, 42, 4, 6, 82⟩,
  ⟨815, 256, 6, 4, 42⟩,
  ⟨815, 258, 4, 6, 66⟩,
  ⟨815, 260, 4, 6, 66⟩,
  ⟨815, 264, 4, 4, 68⟩,
  ⟨815, 266, 4, 6, 82⟩,
  ⟨815, 288, 4, 4, 66⟩,
  ⟨815, 290, 4, 6, 80⟩,
  ⟨815, 292, 4, 6, 80⟩,
  ⟨815, 296, 4, 6, 82⟩,
  ⟨815, 298, 4, 6, 92⟩,
  ⟨815, 512, 6, 6, 42⟩,
  ⟨815, 513, 4, 6, 66⟩,
  ⟨815, 514, 4, 6, 66⟩,
  ⟨815, 516, 4, 6, 66⟩,
  ⟨815, 517, 4, 8, 82⟩,
  ⟨815, 520, 4, 6, 66⟩,
  ⟨815, 521, 4, 8, 82⟩,
  ⟨815, 522, 4, 8, 82⟩,
  ⟨815, 544, 4, 6, 66⟩,
  ⟨815, 545, 4, 6, 82⟩,
  ⟨815, 546, 4, 6, 82⟩,
  ⟨815, 548, 4, 6, 82⟩,
  ⟨815, 549, 3, 8, 92⟩,
  ⟨815, 552, 4, 6, 82⟩,
  ⟨815, 553, 4, 8, 92⟩,
  ⟨815, 554, 4, 8, 92⟩,
  ⟨815, 768, 4, 6, 66⟩,
  ⟨815, 770, 4, 8, 82⟩,
  ⟨815, 772, 4, 8, 82⟩,
  ⟨815, 776, 4, 6, 82⟩,
  ⟨815, 778, 4, 8, 92⟩,
  ⟨815, 800, 4, 6, 80⟩,
  ⟨815, 802, 4, 8, 90⟩,
  ⟨815, 804, 3, 8, 90⟩,
  ⟨815, 808, 4, 6, 92⟩,
  ⟨815, 810, 4, 8, 96⟩,
  ⟨816, 16, 8, 8, 32⟩,
  ⟨816, 32, 8, 8, 32⟩,
  ⟨816, 256, 8, 6, 32⟩,
  ⟨816, 272, 8, 8, 48⟩,
  ⟨816, 288, 8, 8, 48⟩,
  ⟨816, 512, 8, 8, 32⟩,
  ⟨816, 528, 6, 8, 52⟩,
  ⟨816, 544, 6, 10, 50⟩,
  ⟨816, 768, 8, 8, 50⟩,
  ⟨816, 784, 6, 10, 54⟩,
  ⟨816, 800, 6, 10, 52⟩,
  ⟨817, 1, 6, 6, 38⟩,
  ⟨817, 16, 6, 6, 38⟩,
  ⟨817, 17, 6, 6, 60⟩,
  ⟨817, 32, 6, 6, 38⟩,
  ⟨817, 33, 6, 8, 58⟩,
  ⟨817, 256, 6, 6, 38⟩,
  ⟨817, 272, 6, 8, 58⟩,
  ⟨817, 288, 6, 8, 56⟩,
  ⟨817, 512, 6, 8, 36⟩,
  ⟨817, 513, 6, 8, 56⟩,
  ⟨817, 528, 6, 8, 56⟩,
  ⟨817, 529, 6, 8, 68⟩,
  ⟨817, 544, 6, 8, 56⟩,
  ⟨817, 545, 6, 8, 68⟩,
  ⟨817, 768, 6, 8, 56⟩,
  ⟨817, 784, 6, 8, 68⟩,
  ⟨817, 800, 6, 8, 66⟩]

theorem erdos1011PriceS10A5L9Range815Keys : erdos1011PriceS10A5L9Range815Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range815Domain 815 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range815Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range815Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range815 {R J : Nat}
    (hR : 815 ≤ R ∧ R < 818) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range815Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range815Keys erdos1011PriceS10A5L9Range815Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range815
