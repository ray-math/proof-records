import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range937Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range937Table : List Erdos1011PriceWitness := [
  ⟨937, 1, 6, 6, 46⟩,
  ⟨937, 8, 6, 4, 46⟩,
  ⟨937, 9, 6, 6, 70⟩,
  ⟨937, 32, 6, 4, 44⟩,
  ⟨937, 33, 6, 6, 70⟩,
  ⟨937, 40, 6, 4, 70⟩,
  ⟨937, 41, 6, 6, 82⟩,
  ⟨937, 128, 6, 6, 46⟩,
  ⟨937, 129, 6, 6, 72⟩,
  ⟨937, 136, 6, 6, 70⟩,
  ⟨937, 137, 6, 6, 84⟩,
  ⟨937, 160, 6, 6, 70⟩,
  ⟨937, 161, 6, 6, 86⟩,
  ⟨937, 168, 6, 6, 84⟩,
  ⟨937, 169, 6, 8, 88⟩,
  ⟨937, 256, 6, 8, 44⟩,
  ⟨937, 264, 6, 8, 70⟩,
  ⟨937, 288, 6, 6, 70⟩,
  ⟨937, 296, 6, 8, 84⟩,
  ⟨937, 512, 6, 8, 44⟩,
  ⟨937, 513, 6, 8, 70⟩,
  ⟨937, 520, 6, 8, 70⟩,
  ⟨937, 521, 4, 8, 84⟩,
  ⟨937, 544, 6, 6, 70⟩,
  ⟨937, 545, 6, 8, 84⟩,
  ⟨937, 552, 6, 8, 84⟩,
  ⟨937, 553, 6, 8, 86⟩,
  ⟨937, 640, 6, 8, 70⟩,
  ⟨937, 641, 4, 8, 84⟩,
  ⟨937, 648, 6, 8, 84⟩,
  ⟨937, 649, 4, 8, 86⟩,
  ⟨937, 672, 6, 8, 84⟩,
  ⟨937, 673, 4, 8, 90⟩,
  ⟨937, 680, 6, 8, 88⟩,
  ⟨937, 681, 6, 8, 84⟩,
  ⟨937, 768, 4, 8, 68⟩,
  ⟨937, 776, 4, 8, 80⟩,
  ⟨937, 800, 4, 8, 80⟩,
  ⟨937, 808, 4, 8, 86⟩]

theorem erdos1011PriceS10A5L9Range937Keys : erdos1011PriceS10A5L9Range937Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range937Domain 937 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range937Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range937Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range937 {R J : Nat}
    (hR : 937 ≤ R ∧ R < 938) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range937Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range937Keys erdos1011PriceS10A5L9Range937Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range937
