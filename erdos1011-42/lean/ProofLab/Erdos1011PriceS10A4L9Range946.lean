import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range946Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range946Table : List Erdos1011PriceWitness := [
  ⟨946, 2, 6, 4, 42⟩,
  ⟨946, 16, 6, 6, 42⟩,
  ⟨946, 18, 6, 6, 66⟩,
  ⟨946, 32, 6, 6, 42⟩,
  ⟨946, 34, 6, 6, 66⟩,
  ⟨946, 128, 6, 6, 42⟩,
  ⟨946, 130, 6, 6, 66⟩,
  ⟨946, 144, 6, 6, 68⟩,
  ⟨946, 146, 6, 6, 80⟩,
  ⟨946, 160, 6, 6, 70⟩,
  ⟨946, 162, 6, 6, 84⟩,
  ⟨946, 256, 6, 6, 42⟩,
  ⟨946, 258, 6, 6, 68⟩,
  ⟨946, 272, 6, 6, 68⟩,
  ⟨946, 274, 6, 8, 82⟩,
  ⟨946, 288, 6, 6, 66⟩,
  ⟨946, 290, 6, 6, 82⟩,
  ⟨946, 512, 6, 8, 40⟩,
  ⟨946, 514, 6, 8, 66⟩,
  ⟨946, 528, 4, 8, 62⟩,
  ⟨946, 530, 4, 8, 72⟩,
  ⟨946, 544, 6, 8, 66⟩,
  ⟨946, 546, 4, 8, 78⟩,
  ⟨946, 640, 6, 8, 66⟩,
  ⟨946, 642, 4, 8, 78⟩,
  ⟨946, 656, 4, 8, 70⟩,
  ⟨946, 658, 4, 8, 72⟩,
  ⟨946, 672, 4, 8, 76⟩,
  ⟨946, 674, 4, 8, 78⟩,
  ⟨946, 768, 6, 8, 66⟩,
  ⟨946, 770, 4, 8, 78⟩,
  ⟨946, 784, 4, 8, 70⟩,
  ⟨946, 786, 4, 8, 72⟩,
  ⟨946, 800, 4, 8, 76⟩,
  ⟨946, 802, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L9Range946Keys : erdos1011PriceS10A4L9Range946Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range946Domain 946 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range946Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range946Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range946 {R J : Nat}
    (hR : 946 ≤ R ∧ R < 947) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range946Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range946Keys erdos1011PriceS10A4L9Range946Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range946
