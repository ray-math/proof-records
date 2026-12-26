import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range823Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range823Table : List Erdos1011PriceWitness := [
  ⟨823, 1, 6, 6, 52⟩,
  ⟨823, 2, 6, 6, 52⟩,
  ⟨823, 4, 6, 4, 52⟩,
  ⟨823, 5, 6, 6, 84⟩,
  ⟨823, 16, 6, 4, 52⟩,
  ⟨823, 18, 6, 6, 84⟩,
  ⟨823, 20, 6, 6, 84⟩,
  ⟨823, 32, 6, 6, 52⟩,
  ⟨823, 33, 6, 8, 82⟩,
  ⟨823, 34, 6, 8, 82⟩,
  ⟨823, 36, 6, 6, 84⟩,
  ⟨823, 37, 6, 8, 102⟩,
  ⟨823, 48, 6, 6, 84⟩,
  ⟨823, 50, 6, 8, 102⟩,
  ⟨823, 52, 6, 8, 104⟩,
  ⟨823, 256, 6, 6, 52⟩,
  ⟨823, 257, 6, 8, 82⟩,
  ⟨823, 258, 6, 8, 82⟩,
  ⟨823, 260, 6, 6, 84⟩,
  ⟨823, 261, 6, 8, 102⟩,
  ⟨823, 272, 6, 6, 84⟩,
  ⟨823, 274, 6, 8, 102⟩,
  ⟨823, 276, 6, 8, 104⟩,
  ⟨823, 288, 6, 8, 82⟩,
  ⟨823, 289, 4, 8, 96⟩,
  ⟨823, 290, 4, 8, 96⟩,
  ⟨823, 292, 6, 8, 102⟩,
  ⟨823, 293, 4, 8, 102⟩,
  ⟨823, 304, 6, 8, 102⟩,
  ⟨823, 306, 4, 8, 102⟩,
  ⟨823, 308, 4, 8, 110⟩,
  ⟨823, 512, 6, 6, 52⟩,
  ⟨823, 513, 6, 8, 82⟩,
  ⟨823, 514, 6, 8, 82⟩,
  ⟨823, 516, 6, 6, 84⟩,
  ⟨823, 517, 6, 8, 102⟩,
  ⟨823, 528, 6, 6, 84⟩,
  ⟨823, 530, 6, 8, 102⟩,
  ⟨823, 532, 6, 8, 104⟩,
  ⟨823, 544, 6, 8, 82⟩,
  ⟨823, 545, 4, 8, 96⟩,
  ⟨823, 546, 4, 8, 96⟩,
  ⟨823, 548, 6, 8, 102⟩,
  ⟨823, 549, 4, 8, 102⟩,
  ⟨823, 560, 6, 8, 102⟩,
  ⟨823, 562, 4, 8, 102⟩,
  ⟨823, 564, 4, 8, 110⟩,
  ⟨823, 768, 6, 8, 82⟩,
  ⟨823, 769, 4, 8, 96⟩,
  ⟨823, 770, 4, 8, 96⟩,
  ⟨823, 772, 6, 8, 102⟩,
  ⟨823, 773, 4, 8, 102⟩,
  ⟨823, 784, 6, 8, 102⟩,
  ⟨823, 786, 4, 8, 102⟩,
  ⟨823, 788, 4, 8, 110⟩,
  ⟨823, 800, 4, 8, 96⟩,
  ⟨823, 801, 4, 8, 94⟩,
  ⟨823, 802, 4, 8, 94⟩,
  ⟨823, 804, 4, 8, 102⟩,
  ⟨823, 816, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range823Keys : erdos1011PriceS10A4L5Range823Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range823Domain 823 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range823Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range823Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range823 {R J : Nat}
    (hR : 823 ≤ R ∧ R < 824) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range823Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range823Keys erdos1011PriceS10A4L5Range823Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range823
