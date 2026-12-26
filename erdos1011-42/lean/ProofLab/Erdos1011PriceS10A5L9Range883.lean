import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range883Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range883Table : List Erdos1011PriceWitness := [
  ⟨883, 1, 4, 6, 42⟩,
  ⟨883, 2, 6, 4, 42⟩,
  ⟨883, 16, 6, 4, 42⟩,
  ⟨883, 17, 4, 6, 64⟩,
  ⟨883, 18, 4, 6, 64⟩,
  ⟨883, 32, 4, 6, 42⟩,
  ⟨883, 33, 4, 6, 64⟩,
  ⟨883, 34, 4, 6, 64⟩,
  ⟨883, 64, 6, 4, 40⟩,
  ⟨883, 65, 4, 6, 64⟩,
  ⟨883, 66, 4, 4, 66⟩,
  ⟨883, 80, 4, 4, 66⟩,
  ⟨883, 81, 4, 6, 80⟩,
  ⟨883, 82, 4, 6, 78⟩,
  ⟨883, 256, 6, 4, 40⟩,
  ⟨883, 258, 4, 4, 66⟩,
  ⟨883, 272, 4, 4, 66⟩,
  ⟨883, 274, 4, 6, 78⟩,
  ⟨883, 288, 4, 6, 64⟩,
  ⟨883, 290, 4, 6, 80⟩,
  ⟨883, 320, 4, 4, 68⟩,
  ⟨883, 322, 4, 6, 82⟩,
  ⟨883, 336, 4, 6, 82⟩,
  ⟨883, 338, 4, 6, 90⟩,
  ⟨883, 512, 4, 6, 42⟩,
  ⟨883, 513, 4, 6, 64⟩,
  ⟨883, 514, 4, 6, 64⟩,
  ⟨883, 528, 4, 6, 64⟩,
  ⟨883, 529, 4, 8, 80⟩,
  ⟨883, 530, 4, 6, 80⟩,
  ⟨883, 544, 4, 6, 64⟩,
  ⟨883, 545, 3, 8, 78⟩,
  ⟨883, 546, 4, 8, 80⟩,
  ⟨883, 576, 4, 6, 64⟩,
  ⟨883, 577, 4, 8, 80⟩,
  ⟨883, 578, 4, 6, 80⟩,
  ⟨883, 592, 4, 6, 80⟩,
  ⟨883, 593, 3, 8, 90⟩,
  ⟨883, 594, 4, 8, 88⟩,
  ⟨883, 768, 4, 6, 64⟩,
  ⟨883, 770, 4, 6, 80⟩,
  ⟨883, 784, 4, 6, 80⟩,
  ⟨883, 786, 4, 8, 88⟩,
  ⟨883, 800, 4, 8, 80⟩,
  ⟨883, 802, 3, 8, 90⟩,
  ⟨883, 832, 4, 6, 82⟩,
  ⟨883, 834, 4, 8, 92⟩,
  ⟨883, 848, 4, 8, 92⟩,
  ⟨883, 850, 4, 8, 94⟩]

theorem erdos1011PriceS10A5L9Range883Keys : erdos1011PriceS10A5L9Range883Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range883Domain 883 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range883Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range883Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range883 {R J : Nat}
    (hR : 883 ≤ R ∧ R < 884) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range883Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range883Keys erdos1011PriceS10A5L9Range883Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range883
