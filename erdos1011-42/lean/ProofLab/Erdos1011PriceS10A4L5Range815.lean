import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range815Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range815Table : List Erdos1011PriceWitness := [
  ⟨815, 1, 6, 4, 52⟩,
  ⟨815, 2, 6, 6, 52⟩,
  ⟨815, 4, 6, 6, 52⟩,
  ⟨815, 5, 6, 6, 84⟩,
  ⟨815, 8, 6, 4, 52⟩,
  ⟨815, 9, 6, 6, 84⟩,
  ⟨815, 10, 6, 6, 84⟩,
  ⟨815, 32, 6, 6, 52⟩,
  ⟨815, 33, 6, 6, 84⟩,
  ⟨815, 34, 6, 8, 82⟩,
  ⟨815, 36, 6, 8, 82⟩,
  ⟨815, 37, 6, 8, 102⟩,
  ⟨815, 40, 6, 6, 84⟩,
  ⟨815, 41, 6, 8, 104⟩,
  ⟨815, 42, 6, 8, 102⟩,
  ⟨815, 256, 6, 6, 52⟩,
  ⟨815, 257, 6, 6, 84⟩,
  ⟨815, 258, 6, 8, 82⟩,
  ⟨815, 260, 6, 8, 82⟩,
  ⟨815, 261, 6, 8, 102⟩,
  ⟨815, 264, 6, 6, 84⟩,
  ⟨815, 265, 6, 8, 104⟩,
  ⟨815, 266, 6, 8, 102⟩,
  ⟨815, 288, 6, 8, 82⟩,
  ⟨815, 289, 6, 8, 102⟩,
  ⟨815, 290, 4, 8, 96⟩,
  ⟨815, 292, 4, 8, 96⟩,
  ⟨815, 293, 4, 8, 102⟩,
  ⟨815, 296, 6, 8, 102⟩,
  ⟨815, 297, 4, 8, 110⟩,
  ⟨815, 298, 4, 8, 102⟩,
  ⟨815, 512, 6, 6, 52⟩,
  ⟨815, 513, 6, 6, 84⟩,
  ⟨815, 514, 6, 8, 82⟩,
  ⟨815, 516, 6, 8, 82⟩,
  ⟨815, 517, 6, 8, 102⟩,
  ⟨815, 520, 6, 6, 84⟩,
  ⟨815, 521, 6, 8, 104⟩,
  ⟨815, 522, 6, 8, 102⟩,
  ⟨815, 544, 6, 8, 82⟩,
  ⟨815, 545, 6, 8, 102⟩,
  ⟨815, 546, 4, 8, 96⟩,
  ⟨815, 548, 4, 8, 96⟩,
  ⟨815, 549, 4, 8, 102⟩,
  ⟨815, 552, 6, 8, 102⟩,
  ⟨815, 553, 4, 8, 110⟩,
  ⟨815, 554, 4, 8, 102⟩,
  ⟨815, 768, 6, 8, 82⟩,
  ⟨815, 769, 6, 8, 102⟩,
  ⟨815, 770, 4, 8, 96⟩,
  ⟨815, 772, 4, 8, 96⟩,
  ⟨815, 773, 4, 8, 102⟩,
  ⟨815, 776, 6, 8, 102⟩,
  ⟨815, 777, 4, 8, 110⟩,
  ⟨815, 778, 4, 8, 102⟩,
  ⟨815, 800, 4, 8, 96⟩,
  ⟨815, 801, 4, 8, 102⟩,
  ⟨815, 802, 4, 8, 94⟩,
  ⟨815, 804, 4, 8, 94⟩,
  ⟨815, 808, 4, 8, 102⟩,
  ⟨816, 16, 8, 8, 32⟩,
  ⟨816, 32, 8, 8, 32⟩,
  ⟨816, 48, 8, 8, 48⟩,
  ⟨816, 256, 8, 8, 32⟩,
  ⟨816, 272, 8, 8, 48⟩,
  ⟨816, 288, 8, 8, 48⟩,
  ⟨816, 304, 8, 8, 48⟩,
  ⟨816, 512, 8, 8, 32⟩,
  ⟨816, 528, 8, 8, 48⟩,
  ⟨816, 544, 8, 8, 48⟩,
  ⟨816, 560, 8, 8, 48⟩,
  ⟨816, 768, 8, 8, 48⟩,
  ⟨816, 784, 8, 8, 48⟩,
  ⟨816, 800, 6, 8, 46⟩,
  ⟨816, 816, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range815Keys : erdos1011PriceS10A4L5Range815Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range815Domain 815 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range815Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range815Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range815 {R J : Nat}
    (hR : 815 ≤ R ∧ R < 817) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range815Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range815Keys erdos1011PriceS10A4L5Range815Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range815
