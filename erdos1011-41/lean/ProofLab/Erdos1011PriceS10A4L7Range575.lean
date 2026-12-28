import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range575Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range575Table : List Erdos1011PriceWitness := [
  ⟨575, 1, 6, 4, 52⟩,
  ⟨575, 2, 6, 6, 52⟩,
  ⟨575, 4, 6, 6, 52⟩,
  ⟨575, 5, 6, 6, 84⟩,
  ⟨575, 8, 6, 6, 52⟩,
  ⟨575, 9, 6, 6, 84⟩,
  ⟨575, 10, 6, 8, 82⟩,
  ⟨575, 16, 6, 6, 52⟩,
  ⟨575, 17, 6, 6, 84⟩,
  ⟨575, 18, 6, 8, 82⟩,
  ⟨575, 20, 6, 8, 82⟩,
  ⟨575, 21, 6, 8, 102⟩,
  ⟨575, 32, 6, 4, 52⟩,
  ⟨575, 33, 6, 6, 84⟩,
  ⟨575, 34, 6, 6, 84⟩,
  ⟨575, 36, 6, 6, 84⟩,
  ⟨575, 37, 6, 8, 104⟩,
  ⟨575, 40, 6, 6, 84⟩,
  ⟨575, 41, 6, 8, 104⟩,
  ⟨575, 42, 6, 8, 102⟩,
  ⟨575, 512, 6, 6, 52⟩,
  ⟨575, 513, 6, 6, 84⟩,
  ⟨575, 514, 6, 8, 82⟩,
  ⟨575, 516, 6, 8, 82⟩,
  ⟨575, 517, 6, 8, 102⟩,
  ⟨575, 520, 6, 8, 82⟩,
  ⟨575, 521, 6, 8, 102⟩,
  ⟨575, 522, 4, 8, 96⟩,
  ⟨575, 528, 6, 8, 82⟩,
  ⟨575, 529, 6, 8, 102⟩,
  ⟨575, 530, 4, 8, 96⟩,
  ⟨575, 532, 4, 8, 96⟩,
  ⟨575, 533, 4, 8, 102⟩,
  ⟨575, 544, 6, 6, 84⟩,
  ⟨575, 545, 6, 8, 104⟩,
  ⟨575, 546, 6, 8, 102⟩,
  ⟨575, 548, 6, 8, 102⟩,
  ⟨575, 549, 4, 8, 110⟩,
  ⟨575, 552, 6, 8, 102⟩,
  ⟨575, 553, 4, 8, 110⟩,
  ⟨575, 554, 4, 8, 102⟩,
  ⟨576, 64, 8, 8, 16⟩,
  ⟨576, 512, 8, 8, 16⟩,
  ⟨576, 576, 0, 8, 16⟩,
  ⟨577, 1, 8, 8, 24⟩,
  ⟨577, 64, 8, 8, 24⟩,
  ⟨577, 512, 8, 8, 24⟩,
  ⟨577, 513, 8, 8, 32⟩,
  ⟨577, 576, 8, 8, 32⟩,
  ⟨578, 2, 8, 8, 24⟩,
  ⟨578, 64, 8, 8, 24⟩,
  ⟨578, 66, 8, 8, 32⟩,
  ⟨578, 512, 8, 8, 24⟩,
  ⟨578, 514, 8, 8, 32⟩,
  ⟨578, 576, 8, 8, 32⟩,
  ⟨578, 578, 0, 8, 24⟩,
  ⟨579, 1, 8, 8, 32⟩,
  ⟨579, 2, 8, 8, 32⟩,
  ⟨579, 64, 8, 8, 32⟩,
  ⟨579, 66, 8, 8, 48⟩,
  ⟨579, 512, 8, 8, 32⟩,
  ⟨579, 513, 8, 8, 48⟩,
  ⟨579, 514, 8, 8, 48⟩,
  ⟨579, 576, 8, 8, 48⟩,
  ⟨579, 578, 8, 8, 48⟩,
  ⟨580, 4, 8, 8, 24⟩,
  ⟨580, 64, 8, 8, 24⟩,
  ⟨580, 68, 8, 8, 32⟩,
  ⟨580, 512, 8, 8, 24⟩,
  ⟨580, 516, 8, 8, 32⟩,
  ⟨580, 576, 8, 8, 32⟩,
  ⟨580, 580, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range575Keys : erdos1011PriceS10A4L7Range575Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range575Domain 575 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range575Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range575Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range575 {R J : Nat}
    (hR : 575 ≤ R ∧ R < 581) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range575Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range575Keys erdos1011PriceS10A4L7Range575Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range575
