import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range247Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range247Table : List Erdos1011PriceWitness := [
  ⟨247, 1, 4, 2, 34⟩,
  ⟨247, 2, 4, 4, 34⟩,
  ⟨247, 4, 4, 2, 34⟩,
  ⟨247, 5, 4, 4, 54⟩,
  ⟨247, 16, 4, 2, 34⟩,
  ⟨247, 17, 4, 4, 54⟩,
  ⟨247, 18, 3, 5, 55⟩,
  ⟨247, 20, 4, 4, 56⟩,
  ⟨247, 21, 4, 4, 70⟩,
  ⟨247, 32, 4, 4, 34⟩,
  ⟨247, 33, 4, 4, 56⟩,
  ⟨247, 34, 3, 6, 53⟩,
  ⟨247, 36, 4, 4, 56⟩,
  ⟨247, 37, 3, 6, 68⟩,
  ⟨247, 64, 4, 4, 34⟩,
  ⟨247, 65, 4, 4, 56⟩,
  ⟨247, 66, 3, 6, 53⟩,
  ⟨247, 68, 4, 4, 56⟩,
  ⟨247, 69, 3, 6, 68⟩,
  ⟨247, 80, 4, 4, 56⟩,
  ⟨247, 81, 3, 6, 68⟩,
  ⟨247, 82, 3, 6, 66⟩,
  ⟨247, 84, 3, 6, 70⟩,
  ⟨247, 85, 3, 6, 77⟩,
  ⟨247, 128, 4, 2, 34⟩,
  ⟨247, 129, 4, 4, 56⟩,
  ⟨247, 130, 3, 5, 55⟩,
  ⟨247, 132, 4, 4, 54⟩,
  ⟨247, 133, 4, 4, 70⟩,
  ⟨247, 144, 4, 4, 54⟩,
  ⟨247, 145, 4, 4, 70⟩,
  ⟨247, 146, 3, 6, 66⟩,
  ⟨247, 148, 4, 4, 70⟩,
  ⟨247, 149, 4, 6, 80⟩,
  ⟨247, 160, 4, 4, 56⟩,
  ⟨247, 161, 3, 6, 70⟩,
  ⟨247, 162, 3, 6, 66⟩,
  ⟨247, 164, 3, 6, 68⟩,
  ⟨247, 165, 3, 6, 77⟩,
  ⟨248, 8, 6, 4, 30⟩,
  ⟨248, 16, 6, 6, 30⟩,
  ⟨248, 32, 6, 6, 30⟩,
  ⟨248, 40, 6, 6, 50⟩,
  ⟨248, 64, 6, 6, 30⟩,
  ⟨248, 72, 6, 6, 50⟩,
  ⟨248, 80, 4, 8, 50⟩,
  ⟨248, 128, 6, 4, 30⟩,
  ⟨248, 136, 6, 6, 48⟩,
  ⟨248, 144, 6, 6, 50⟩,
  ⟨248, 160, 6, 6, 50⟩,
  ⟨248, 168, 4, 8, 60⟩,
  ⟨249, 1, 6, 2, 34⟩,
  ⟨249, 8, 6, 4, 36⟩,
  ⟨249, 9, 4, 4, 54⟩,
  ⟨249, 16, 4, 6, 36⟩,
  ⟨249, 17, 4, 6, 54⟩,
  ⟨249, 32, 4, 6, 36⟩,
  ⟨249, 33, 4, 6, 54⟩,
  ⟨249, 40, 4, 6, 54⟩,
  ⟨249, 41, 4, 6, 64⟩,
  ⟨249, 64, 4, 6, 36⟩,
  ⟨249, 65, 4, 6, 54⟩,
  ⟨249, 72, 4, 6, 54⟩,
  ⟨249, 73, 4, 6, 64⟩,
  ⟨249, 80, 4, 6, 54⟩,
  ⟨249, 81, 4, 6, 66⟩,
  ⟨249, 128, 6, 4, 34⟩,
  ⟨249, 129, 4, 4, 56⟩,
  ⟨249, 136, 4, 4, 56⟩,
  ⟨249, 137, 4, 6, 66⟩,
  ⟨249, 144, 4, 6, 54⟩,
  ⟨249, 145, 4, 6, 66⟩,
  ⟨249, 160, 4, 6, 54⟩,
  ⟨249, 161, 4, 6, 66⟩,
  ⟨249, 168, 4, 6, 66⟩,
  ⟨249, 169, 4, 6, 72⟩]

theorem erdos1011PriceS9A4L9Range247Keys : erdos1011PriceS9A4L9Range247Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range247Domain 247 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range247Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range247Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range247 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 250) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range247Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range247Keys erdos1011PriceS9A4L9Range247Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range247
