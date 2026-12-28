import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range947Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range947Table : List Erdos1011PriceWitness := [
  ⟨947, 1, 4, 6, 42⟩,
  ⟨947, 2, 6, 4, 42⟩,
  ⟨947, 16, 6, 4, 42⟩,
  ⟨947, 17, 4, 6, 64⟩,
  ⟨947, 18, 4, 6, 64⟩,
  ⟨947, 32, 6, 4, 40⟩,
  ⟨947, 33, 4, 6, 64⟩,
  ⟨947, 34, 4, 4, 66⟩,
  ⟨947, 128, 6, 4, 40⟩,
  ⟨947, 129, 4, 6, 64⟩,
  ⟨947, 130, 4, 4, 66⟩,
  ⟨947, 144, 4, 4, 66⟩,
  ⟨947, 145, 4, 6, 80⟩,
  ⟨947, 146, 4, 6, 78⟩,
  ⟨947, 160, 4, 4, 68⟩,
  ⟨947, 161, 4, 6, 82⟩,
  ⟨947, 162, 4, 6, 82⟩,
  ⟨947, 256, 4, 6, 42⟩,
  ⟨947, 258, 4, 6, 64⟩,
  ⟨947, 272, 4, 6, 64⟩,
  ⟨947, 274, 4, 6, 80⟩,
  ⟨947, 288, 4, 6, 64⟩,
  ⟨947, 290, 4, 6, 80⟩,
  ⟨947, 512, 4, 6, 42⟩,
  ⟨947, 513, 4, 6, 64⟩,
  ⟨947, 514, 4, 6, 64⟩,
  ⟨947, 528, 4, 6, 64⟩,
  ⟨947, 529, 4, 8, 80⟩,
  ⟨947, 530, 4, 6, 80⟩,
  ⟨947, 544, 4, 6, 64⟩,
  ⟨947, 545, 4, 8, 80⟩,
  ⟨947, 546, 4, 6, 80⟩,
  ⟨947, 640, 4, 6, 64⟩,
  ⟨947, 641, 4, 8, 80⟩,
  ⟨947, 642, 4, 6, 80⟩,
  ⟨947, 656, 4, 6, 80⟩,
  ⟨947, 657, 3, 8, 90⟩,
  ⟨947, 658, 3, 8, 88⟩,
  ⟨947, 672, 4, 6, 82⟩,
  ⟨947, 673, 4, 8, 92⟩,
  ⟨947, 674, 4, 8, 92⟩,
  ⟨947, 768, 4, 6, 64⟩,
  ⟨947, 770, 4, 8, 80⟩,
  ⟨947, 784, 3, 8, 80⟩,
  ⟨947, 786, 3, 8, 87⟩,
  ⟨947, 800, 4, 8, 80⟩,
  ⟨947, 802, 3, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range947Keys : erdos1011PriceS10A5L9Range947Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range947Domain 947 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range947Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range947Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range947 {R J : Nat}
    (hR : 947 ≤ R ∧ R < 948) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range947Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range947Keys erdos1011PriceS10A5L9Range947Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range947
