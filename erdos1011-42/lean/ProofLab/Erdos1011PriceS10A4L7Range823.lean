import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range823Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range823Table : List Erdos1011PriceWitness := [
  ⟨823, 1, 6, 4, 48⟩,
  ⟨823, 2, 6, 6, 48⟩,
  ⟨823, 4, 6, 4, 48⟩,
  ⟨823, 5, 6, 6, 78⟩,
  ⟨823, 16, 6, 4, 48⟩,
  ⟨823, 17, 6, 6, 78⟩,
  ⟨823, 18, 6, 6, 80⟩,
  ⟨823, 20, 6, 6, 80⟩,
  ⟨823, 21, 6, 6, 100⟩,
  ⟨823, 32, 6, 4, 48⟩,
  ⟨823, 33, 6, 6, 80⟩,
  ⟨823, 34, 6, 6, 80⟩,
  ⟨823, 36, 6, 6, 78⟩,
  ⟨823, 37, 6, 6, 100⟩,
  ⟨823, 256, 6, 6, 48⟩,
  ⟨823, 257, 6, 6, 80⟩,
  ⟨823, 258, 4, 8, 74⟩,
  ⟨823, 260, 6, 6, 80⟩,
  ⟨823, 261, 4, 8, 96⟩,
  ⟨823, 272, 6, 6, 80⟩,
  ⟨823, 273, 4, 8, 96⟩,
  ⟨823, 274, 4, 8, 88⟩,
  ⟨823, 276, 4, 8, 96⟩,
  ⟨823, 277, 4, 8, 102⟩,
  ⟨823, 288, 6, 6, 80⟩,
  ⟨823, 289, 4, 8, 96⟩,
  ⟨823, 290, 4, 8, 88⟩,
  ⟨823, 292, 4, 8, 96⟩,
  ⟨823, 293, 4, 8, 102⟩,
  ⟨823, 512, 6, 6, 48⟩,
  ⟨823, 513, 6, 6, 80⟩,
  ⟨823, 514, 4, 8, 74⟩,
  ⟨823, 516, 6, 6, 80⟩,
  ⟨823, 517, 4, 8, 96⟩,
  ⟨823, 528, 6, 6, 80⟩,
  ⟨823, 529, 4, 8, 96⟩,
  ⟨823, 530, 4, 8, 88⟩,
  ⟨823, 532, 4, 8, 96⟩,
  ⟨823, 533, 4, 8, 102⟩,
  ⟨823, 544, 6, 6, 80⟩,
  ⟨823, 545, 4, 8, 96⟩,
  ⟨823, 546, 4, 8, 88⟩,
  ⟨823, 548, 4, 8, 96⟩,
  ⟨823, 549, 4, 8, 102⟩,
  ⟨823, 768, 4, 8, 74⟩,
  ⟨823, 769, 4, 8, 88⟩,
  ⟨823, 770, 4, 8, 80⟩,
  ⟨823, 772, 4, 8, 88⟩,
  ⟨823, 773, 4, 8, 94⟩,
  ⟨823, 784, 4, 8, 88⟩,
  ⟨823, 785, 4, 8, 94⟩,
  ⟨823, 786, 3, 8, 85⟩,
  ⟨823, 788, 4, 8, 94⟩,
  ⟨823, 800, 4, 8, 88⟩,
  ⟨823, 801, 4, 8, 94⟩,
  ⟨823, 802, 3, 8, 85⟩,
  ⟨823, 804, 4, 8, 94⟩,
  ⟨824, 8, 8, 6, 40⟩,
  ⟨824, 16, 8, 8, 40⟩,
  ⟨824, 32, 8, 6, 40⟩,
  ⟨824, 40, 8, 8, 64⟩,
  ⟨824, 256, 8, 8, 40⟩,
  ⟨824, 264, 8, 8, 64⟩,
  ⟨824, 272, 6, 8, 62⟩,
  ⟨824, 288, 8, 8, 64⟩,
  ⟨824, 296, 6, 8, 72⟩,
  ⟨824, 512, 8, 8, 40⟩,
  ⟨824, 520, 8, 8, 64⟩,
  ⟨824, 528, 6, 8, 62⟩,
  ⟨824, 544, 8, 8, 64⟩,
  ⟨824, 552, 6, 8, 72⟩,
  ⟨824, 768, 6, 8, 62⟩,
  ⟨824, 776, 6, 8, 68⟩,
  ⟨824, 784, 6, 8, 64⟩,
  ⟨824, 800, 6, 8, 68⟩,
  ⟨824, 808, 6, 8, 62⟩]

theorem erdos1011PriceS10A4L7Range823Keys : erdos1011PriceS10A4L7Range823Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range823Domain 823 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range823Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range823Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range823 {R J : Nat}
    (hR : 823 ≤ R ∧ R < 825) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range823Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range823Keys erdos1011PriceS10A4L7Range823Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range823
