import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range919Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range919Table : List Erdos1011PriceWitness := [
  ⟨919, 1, 6, 6, 52⟩,
  ⟨919, 2, 6, 6, 52⟩,
  ⟨919, 4, 6, 4, 52⟩,
  ⟨919, 5, 6, 6, 84⟩,
  ⟨919, 16, 6, 4, 52⟩,
  ⟨919, 18, 6, 6, 84⟩,
  ⟨919, 20, 6, 6, 84⟩,
  ⟨919, 128, 6, 6, 52⟩,
  ⟨919, 129, 6, 8, 82⟩,
  ⟨919, 130, 6, 8, 82⟩,
  ⟨919, 132, 6, 6, 84⟩,
  ⟨919, 133, 6, 8, 102⟩,
  ⟨919, 144, 6, 6, 84⟩,
  ⟨919, 146, 6, 8, 102⟩,
  ⟨919, 148, 6, 8, 104⟩,
  ⟨919, 256, 6, 6, 52⟩,
  ⟨919, 257, 6, 8, 82⟩,
  ⟨919, 258, 6, 8, 82⟩,
  ⟨919, 260, 6, 6, 84⟩,
  ⟨919, 261, 6, 8, 102⟩,
  ⟨919, 272, 6, 6, 84⟩,
  ⟨919, 274, 6, 8, 102⟩,
  ⟨919, 276, 6, 8, 104⟩,
  ⟨919, 384, 6, 8, 82⟩,
  ⟨919, 385, 4, 8, 96⟩,
  ⟨919, 386, 4, 8, 96⟩,
  ⟨919, 388, 6, 8, 102⟩,
  ⟨919, 389, 4, 8, 102⟩,
  ⟨919, 400, 6, 8, 102⟩,
  ⟨919, 402, 4, 8, 102⟩,
  ⟨919, 404, 4, 8, 110⟩,
  ⟨919, 512, 6, 6, 52⟩,
  ⟨919, 513, 6, 8, 82⟩,
  ⟨919, 514, 6, 8, 82⟩,
  ⟨919, 516, 6, 6, 84⟩,
  ⟨919, 517, 6, 8, 102⟩,
  ⟨919, 528, 6, 6, 84⟩,
  ⟨919, 530, 6, 8, 102⟩,
  ⟨919, 532, 6, 8, 104⟩,
  ⟨919, 640, 6, 8, 82⟩,
  ⟨919, 641, 4, 8, 96⟩,
  ⟨919, 642, 4, 8, 96⟩,
  ⟨919, 644, 6, 8, 102⟩,
  ⟨919, 645, 4, 8, 102⟩,
  ⟨919, 656, 6, 8, 102⟩,
  ⟨919, 658, 4, 8, 102⟩,
  ⟨919, 660, 4, 8, 110⟩,
  ⟨919, 768, 6, 8, 82⟩,
  ⟨919, 769, 4, 8, 96⟩,
  ⟨919, 770, 4, 8, 96⟩,
  ⟨919, 772, 6, 8, 102⟩,
  ⟨919, 773, 4, 8, 102⟩,
  ⟨919, 784, 6, 8, 102⟩,
  ⟨919, 786, 4, 8, 102⟩,
  ⟨919, 788, 4, 8, 110⟩,
  ⟨919, 896, 4, 8, 96⟩,
  ⟨919, 897, 4, 8, 94⟩,
  ⟨919, 898, 4, 8, 94⟩,
  ⟨919, 900, 4, 8, 102⟩,
  ⟨919, 912, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range919Keys : erdos1011PriceS10A4L5Range919Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range919Domain 919 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range919Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range919Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range919 {R J : Nat}
    (hR : 919 ≤ R ∧ R < 920) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range919Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range919Keys erdos1011PriceS10A4L5Range919Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range919
