import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range283Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range283Table : List Erdos1011PriceWitness := [
  ⟨283, 1, 8, 8, 42⟩,
  ⟨283, 2, 8, 6, 42⟩,
  ⟨283, 8, 8, 6, 42⟩,
  ⟨283, 9, 6, 8, 66⟩,
  ⟨283, 10, 8, 8, 68⟩,
  ⟨283, 16, 8, 8, 42⟩,
  ⟨283, 17, 6, 10, 64⟩,
  ⟨283, 18, 8, 8, 66⟩,
  ⟨283, 256, 8, 8, 42⟩,
  ⟨283, 258, 8, 8, 66⟩,
  ⟨283, 264, 8, 8, 66⟩,
  ⟨283, 266, 8, 8, 80⟩,
  ⟨283, 272, 8, 8, 68⟩,
  ⟨283, 274, 8, 8, 78⟩,
  ⟨284, 4, 8, 8, 38⟩,
  ⟨284, 8, 8, 10, 36⟩,
  ⟨284, 16, 8, 8, 38⟩,
  ⟨284, 20, 8, 10, 56⟩,
  ⟨284, 256, 8, 8, 38⟩,
  ⟨284, 260, 8, 8, 54⟩,
  ⟨284, 264, 8, 10, 54⟩,
  ⟨284, 272, 8, 8, 56⟩,
  ⟨284, 276, 8, 10, 58⟩,
  ⟨285, 1, 8, 6, 42⟩,
  ⟨285, 4, 8, 6, 42⟩,
  ⟨285, 5, 8, 8, 68⟩,
  ⟨285, 8, 8, 8, 42⟩,
  ⟨285, 9, 6, 8, 66⟩,
  ⟨285, 16, 8, 8, 42⟩,
  ⟨285, 17, 8, 8, 66⟩,
  ⟨285, 20, 8, 8, 66⟩,
  ⟨285, 21, 8, 8, 80⟩,
  ⟨285, 256, 8, 8, 42⟩,
  ⟨285, 260, 8, 8, 66⟩,
  ⟨285, 264, 6, 10, 64⟩,
  ⟨285, 272, 8, 8, 68⟩,
  ⟨285, 276, 8, 8, 78⟩,
  ⟨286, 2, 8, 6, 44⟩,
  ⟨286, 4, 8, 8, 44⟩,
  ⟨286, 8, 8, 8, 44⟩,
  ⟨286, 10, 8, 8, 70⟩,
  ⟨286, 16, 8, 8, 44⟩,
  ⟨286, 18, 8, 8, 68⟩,
  ⟨286, 20, 8, 10, 70⟩,
  ⟨286, 256, 8, 6, 42⟩,
  ⟨286, 258, 8, 8, 68⟩,
  ⟨286, 260, 8, 8, 68⟩,
  ⟨286, 264, 8, 8, 68⟩,
  ⟨286, 266, 8, 10, 80⟩,
  ⟨286, 272, 8, 8, 68⟩,
  ⟨286, 274, 8, 8, 78⟩,
  ⟨286, 276, 8, 10, 80⟩,
  ⟨287, 1, 6, 6, 44⟩,
  ⟨287, 2, 6, 6, 44⟩,
  ⟨287, 4, 6, 6, 44⟩,
  ⟨287, 5, 6, 8, 70⟩,
  ⟨287, 8, 6, 6, 44⟩,
  ⟨287, 9, 6, 8, 70⟩,
  ⟨287, 10, 6, 8, 70⟩,
  ⟨287, 16, 6, 6, 44⟩,
  ⟨287, 17, 6, 8, 70⟩,
  ⟨287, 18, 6, 8, 70⟩,
  ⟨287, 20, 6, 8, 70⟩,
  ⟨287, 21, 6, 8, 88⟩,
  ⟨287, 256, 6, 6, 44⟩,
  ⟨287, 258, 6, 8, 70⟩,
  ⟨287, 260, 6, 8, 70⟩,
  ⟨287, 264, 6, 8, 70⟩,
  ⟨287, 266, 6, 8, 88⟩,
  ⟨287, 272, 6, 6, 70⟩,
  ⟨287, 274, 6, 8, 86⟩,
  ⟨287, 276, 6, 8, 86⟩,
  ⟨288, 32, 10, 10, 20⟩,
  ⟨288, 256, 10, 10, 20⟩,
  ⟨288, 288, 0, 10, 20⟩,
  ⟨289, 1, 10, 10, 30⟩,
  ⟨289, 32, 10, 8, 30⟩,
  ⟨289, 33, 10, 10, 40⟩,
  ⟨289, 256, 10, 10, 30⟩,
  ⟨289, 288, 8, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range283Keys : erdos1011PriceS10A5L9Range283Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range283Domain 283 7 := by decide +kernel

theorem erdos1011PriceS10A5L9Range283Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range283Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range283 {R J : Nat}
    (hR : 283 ≤ R ∧ R < 290) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range283Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range283Keys erdos1011PriceS10A5L9Range283Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range283
