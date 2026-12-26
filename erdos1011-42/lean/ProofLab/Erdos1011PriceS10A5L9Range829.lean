import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range829Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range829Table : List Erdos1011PriceWitness := [
  ⟨829, 1, 6, 4, 40⟩,
  ⟨829, 4, 6, 4, 40⟩,
  ⟨829, 5, 4, 4, 68⟩,
  ⟨829, 8, 4, 6, 42⟩,
  ⟨829, 9, 4, 6, 64⟩,
  ⟨829, 16, 4, 6, 42⟩,
  ⟨829, 17, 4, 6, 64⟩,
  ⟨829, 20, 4, 6, 64⟩,
  ⟨829, 21, 4, 6, 82⟩,
  ⟨829, 32, 6, 4, 42⟩,
  ⟨829, 33, 4, 4, 66⟩,
  ⟨829, 36, 4, 4, 66⟩,
  ⟨829, 37, 4, 6, 82⟩,
  ⟨829, 40, 4, 6, 64⟩,
  ⟨829, 41, 4, 6, 80⟩,
  ⟨829, 256, 6, 4, 42⟩,
  ⟨829, 260, 4, 4, 66⟩,
  ⟨829, 264, 4, 6, 64⟩,
  ⟨829, 272, 4, 6, 64⟩,
  ⟨829, 276, 4, 6, 80⟩,
  ⟨829, 288, 4, 6, 64⟩,
  ⟨829, 292, 4, 6, 78⟩,
  ⟨829, 296, 4, 6, 80⟩,
  ⟨829, 512, 4, 6, 42⟩,
  ⟨829, 513, 4, 6, 64⟩,
  ⟨829, 516, 4, 6, 64⟩,
  ⟨829, 517, 4, 6, 82⟩,
  ⟨829, 520, 4, 6, 64⟩,
  ⟨829, 521, 4, 8, 80⟩,
  ⟨829, 528, 4, 6, 64⟩,
  ⟨829, 529, 4, 8, 80⟩,
  ⟨829, 532, 4, 8, 80⟩,
  ⟨829, 533, 4, 8, 92⟩,
  ⟨829, 544, 4, 6, 64⟩,
  ⟨829, 545, 4, 6, 80⟩,
  ⟨829, 548, 4, 6, 80⟩,
  ⟨829, 549, 4, 8, 92⟩,
  ⟨829, 552, 4, 8, 80⟩,
  ⟨829, 553, 3, 8, 90⟩,
  ⟨829, 768, 4, 6, 64⟩,
  ⟨829, 772, 4, 6, 80⟩,
  ⟨829, 776, 3, 8, 80⟩,
  ⟨829, 784, 4, 8, 80⟩,
  ⟨829, 788, 3, 8, 90⟩,
  ⟨829, 800, 4, 6, 80⟩,
  ⟨829, 804, 3, 8, 88⟩,
  ⟨829, 808, 3, 8, 87⟩]

theorem erdos1011PriceS10A5L9Range829Keys : erdos1011PriceS10A5L9Range829Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range829Domain 829 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range829Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range829Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range829 {R J : Nat}
    (hR : 829 ≤ R ∧ R < 830) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range829Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range829Keys erdos1011PriceS10A5L9Range829Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range829
