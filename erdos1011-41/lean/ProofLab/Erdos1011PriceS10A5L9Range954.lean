import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range954Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range954Table : List Erdos1011PriceWitness := [
  ⟨954, 2, 6, 2, 44⟩,
  ⟨954, 8, 6, 4, 46⟩,
  ⟨954, 10, 6, 4, 76⟩,
  ⟨954, 16, 6, 6, 46⟩,
  ⟨954, 18, 4, 6, 72⟩,
  ⟨954, 32, 6, 4, 46⟩,
  ⟨954, 34, 6, 4, 74⟩,
  ⟨954, 40, 5, 6, 76⟩,
  ⟨954, 42, 4, 6, 92⟩,
  ⟨954, 128, 6, 4, 46⟩,
  ⟨954, 130, 6, 4, 74⟩,
  ⟨954, 136, 5, 6, 76⟩,
  ⟨954, 138, 4, 6, 92⟩,
  ⟨954, 144, 4, 6, 72⟩,
  ⟨954, 146, 4, 6, 86⟩,
  ⟨954, 160, 5, 6, 78⟩,
  ⟨954, 162, 4, 6, 94⟩,
  ⟨954, 168, 4, 6, 94⟩,
  ⟨954, 170, 4, 6, 102⟩,
  ⟨954, 256, 6, 4, 46⟩,
  ⟨954, 258, 6, 4, 76⟩,
  ⟨954, 264, 5, 6, 76⟩,
  ⟨954, 266, 4, 6, 94⟩,
  ⟨954, 272, 4, 6, 72⟩,
  ⟨954, 274, 4, 6, 88⟩,
  ⟨954, 288, 5, 6, 76⟩,
  ⟨954, 290, 4, 6, 92⟩,
  ⟨954, 296, 4, 6, 90⟩,
  ⟨954, 298, 4, 6, 100⟩,
  ⟨954, 512, 6, 6, 46⟩,
  ⟨954, 514, 4, 6, 72⟩,
  ⟨954, 520, 4, 6, 72⟩,
  ⟨954, 522, 4, 6, 88⟩,
  ⟨954, 528, 4, 8, 66⟩,
  ⟨954, 530, 4, 8, 82⟩,
  ⟨954, 544, 4, 6, 72⟩,
  ⟨954, 546, 4, 6, 86⟩,
  ⟨954, 552, 4, 8, 86⟩,
  ⟨954, 554, 4, 8, 94⟩,
  ⟨954, 640, 4, 6, 72⟩,
  ⟨954, 642, 4, 6, 86⟩,
  ⟨954, 648, 4, 8, 86⟩,
  ⟨954, 650, 4, 8, 94⟩,
  ⟨954, 656, 3, 8, 80⟩,
  ⟨954, 658, 3, 8, 87⟩,
  ⟨954, 672, 4, 8, 88⟩,
  ⟨954, 674, 4, 8, 96⟩,
  ⟨954, 680, 4, 8, 96⟩,
  ⟨954, 682, 4, 8, 98⟩,
  ⟨954, 768, 4, 6, 72⟩,
  ⟨954, 770, 4, 6, 88⟩,
  ⟨954, 776, 4, 8, 86⟩,
  ⟨954, 778, 4, 8, 96⟩,
  ⟨954, 784, 3, 8, 82⟩,
  ⟨954, 786, 3, 8, 91⟩,
  ⟨954, 800, 4, 8, 86⟩,
  ⟨954, 802, 4, 8, 94⟩,
  ⟨954, 808, 4, 8, 92⟩,
  ⟨954, 810, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range954Keys : erdos1011PriceS10A5L9Range954Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range954Domain 954 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range954Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range954Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range954 {R J : Nat}
    (hR : 954 ≤ R ∧ R < 955) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range954Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range954Keys erdos1011PriceS10A5L9Range954Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range954
