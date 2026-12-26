import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range957Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range957Table : List Erdos1011PriceWitness := [
  ⟨957, 1, 4, 2, 40⟩,
  ⟨957, 4, 4, 2, 40⟩,
  ⟨957, 5, 4, 4, 66⟩,
  ⟨957, 8, 4, 4, 40⟩,
  ⟨957, 9, 4, 4, 66⟩,
  ⟨957, 16, 4, 4, 40⟩,
  ⟨957, 17, 4, 4, 66⟩,
  ⟨957, 20, 4, 4, 66⟩,
  ⟨957, 21, 4, 6, 86⟩,
  ⟨957, 32, 4, 2, 40⟩,
  ⟨957, 33, 4, 4, 64⟩,
  ⟨957, 36, 4, 4, 64⟩,
  ⟨957, 37, 4, 4, 84⟩,
  ⟨957, 40, 4, 4, 66⟩,
  ⟨957, 41, 4, 6, 84⟩,
  ⟨957, 128, 4, 2, 40⟩,
  ⟨957, 129, 4, 4, 64⟩,
  ⟨957, 132, 4, 4, 64⟩,
  ⟨957, 133, 4, 4, 84⟩,
  ⟨957, 136, 4, 4, 66⟩,
  ⟨957, 137, 4, 6, 84⟩,
  ⟨957, 144, 4, 4, 66⟩,
  ⟨957, 145, 4, 6, 84⟩,
  ⟨957, 148, 4, 6, 84⟩,
  ⟨957, 149, 4, 6, 98⟩,
  ⟨957, 160, 4, 4, 66⟩,
  ⟨957, 161, 4, 4, 84⟩,
  ⟨957, 164, 4, 4, 84⟩,
  ⟨957, 165, 4, 6, 98⟩,
  ⟨957, 168, 4, 6, 86⟩,
  ⟨957, 169, 4, 6, 98⟩,
  ⟨957, 256, 4, 4, 40⟩,
  ⟨957, 260, 4, 4, 66⟩,
  ⟨957, 264, 4, 6, 66⟩,
  ⟨957, 272, 4, 6, 66⟩,
  ⟨957, 276, 3, 7, 83⟩,
  ⟨957, 288, 4, 4, 66⟩,
  ⟨957, 292, 3, 6, 84⟩,
  ⟨957, 296, 3, 7, 83⟩,
  ⟨957, 512, 4, 4, 40⟩,
  ⟨957, 513, 4, 4, 66⟩,
  ⟨957, 516, 4, 4, 66⟩,
  ⟨957, 517, 4, 6, 86⟩,
  ⟨957, 520, 4, 6, 66⟩,
  ⟨957, 521, 3, 6, 83⟩,
  ⟨957, 528, 4, 6, 66⟩,
  ⟨957, 529, 3, 7, 83⟩,
  ⟨957, 532, 3, 7, 83⟩,
  ⟨957, 533, 3, 8, 96⟩,
  ⟨957, 544, 4, 4, 66⟩,
  ⟨957, 545, 3, 6, 84⟩,
  ⟨957, 548, 3, 6, 84⟩,
  ⟨957, 549, 3, 6, 98⟩,
  ⟨957, 552, 3, 7, 83⟩,
  ⟨957, 553, 3, 7, 94⟩,
  ⟨957, 640, 4, 4, 66⟩,
  ⟨957, 641, 3, 6, 84⟩,
  ⟨957, 644, 3, 6, 84⟩,
  ⟨957, 645, 3, 7, 98⟩,
  ⟨957, 648, 3, 7, 83⟩,
  ⟨957, 649, 3, 7, 94⟩,
  ⟨957, 656, 3, 6, 83⟩,
  ⟨957, 657, 3, 7, 94⟩,
  ⟨957, 660, 3, 7, 94⟩,
  ⟨957, 661, 3, 8, 102⟩,
  ⟨957, 672, 4, 6, 86⟩,
  ⟨957, 673, 3, 7, 98⟩,
  ⟨957, 676, 3, 6, 98⟩,
  ⟨957, 677, 3, 8, 106⟩,
  ⟨957, 680, 3, 8, 96⟩,
  ⟨957, 681, 3, 8, 102⟩,
  ⟨957, 768, 3, 7, 65⟩,
  ⟨957, 772, 3, 7, 81⟩,
  ⟨957, 776, 3, 8, 80⟩,
  ⟨957, 784, 3, 8, 80⟩,
  ⟨957, 788, 2, 8, 92⟩,
  ⟨957, 800, 3, 7, 81⟩,
  ⟨957, 804, 2, 8, 92⟩,
  ⟨957, 808, 2, 8, 92⟩]

theorem erdos1011PriceS10A5L9Range957Keys : erdos1011PriceS10A5L9Range957Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range957Domain 957 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range957Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range957Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range957 {R J : Nat}
    (hR : 957 ≤ R ∧ R < 958) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range957Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range957Keys erdos1011PriceS10A5L9Range957Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range957
