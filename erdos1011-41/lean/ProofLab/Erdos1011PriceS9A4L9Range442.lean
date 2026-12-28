import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range442Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range442Table : List Erdos1011PriceWitness := [
  ⟨442, 2, 6, 2, 36⟩,
  ⟨442, 8, 6, 4, 38⟩,
  ⟨442, 10, 4, 4, 60⟩,
  ⟨442, 16, 4, 6, 36⟩,
  ⟨442, 18, 4, 6, 54⟩,
  ⟨442, 32, 6, 4, 38⟩,
  ⟨442, 34, 4, 4, 58⟩,
  ⟨442, 40, 4, 6, 58⟩,
  ⟨442, 42, 4, 6, 68⟩,
  ⟨442, 128, 6, 4, 38⟩,
  ⟨442, 130, 4, 4, 58⟩,
  ⟨442, 136, 4, 6, 58⟩,
  ⟨442, 138, 4, 6, 68⟩,
  ⟨442, 144, 4, 6, 54⟩,
  ⟨442, 146, 3, 6, 64⟩,
  ⟨442, 160, 4, 6, 60⟩,
  ⟨442, 162, 4, 6, 70⟩,
  ⟨442, 168, 4, 6, 70⟩,
  ⟨442, 170, 4, 6, 74⟩,
  ⟨442, 256, 6, 4, 38⟩,
  ⟨442, 258, 4, 4, 60⟩,
  ⟨442, 264, 4, 6, 58⟩,
  ⟨442, 266, 4, 6, 70⟩,
  ⟨442, 272, 4, 6, 54⟩,
  ⟨442, 274, 4, 6, 66⟩,
  ⟨442, 288, 4, 6, 58⟩,
  ⟨442, 290, 4, 6, 68⟩,
  ⟨442, 296, 4, 6, 66⟩,
  ⟨442, 298, 4, 6, 72⟩,
  ⟨443, 1, 4, 4, 34⟩,
  ⟨443, 2, 4, 2, 34⟩,
  ⟨443, 8, 4, 2, 34⟩,
  ⟨443, 9, 4, 4, 56⟩,
  ⟨443, 10, 4, 4, 56⟩,
  ⟨443, 16, 4, 4, 34⟩,
  ⟨443, 17, 3, 6, 53⟩,
  ⟨443, 18, 3, 5, 55⟩,
  ⟨443, 32, 4, 2, 34⟩,
  ⟨443, 33, 4, 4, 56⟩,
  ⟨443, 34, 4, 4, 54⟩,
  ⟨443, 40, 4, 4, 54⟩,
  ⟨443, 41, 3, 6, 68⟩,
  ⟨443, 42, 4, 4, 70⟩,
  ⟨443, 128, 4, 2, 34⟩,
  ⟨443, 129, 4, 4, 56⟩,
  ⟨443, 130, 4, 4, 54⟩,
  ⟨443, 136, 4, 4, 54⟩,
  ⟨443, 137, 3, 6, 68⟩,
  ⟨443, 138, 4, 4, 70⟩,
  ⟨443, 144, 3, 5, 55⟩,
  ⟨443, 145, 3, 6, 66⟩,
  ⟨443, 146, 3, 6, 66⟩,
  ⟨443, 160, 4, 4, 56⟩,
  ⟨443, 161, 3, 6, 70⟩,
  ⟨443, 162, 4, 4, 70⟩,
  ⟨443, 168, 4, 4, 70⟩,
  ⟨443, 169, 3, 6, 77⟩,
  ⟨443, 170, 4, 6, 80⟩,
  ⟨443, 256, 4, 4, 34⟩,
  ⟨443, 258, 4, 4, 56⟩,
  ⟨443, 264, 4, 4, 56⟩,
  ⟨443, 266, 3, 6, 70⟩,
  ⟨443, 272, 3, 6, 53⟩,
  ⟨443, 274, 3, 6, 66⟩,
  ⟨443, 288, 4, 4, 56⟩,
  ⟨443, 290, 3, 6, 68⟩,
  ⟨443, 296, 3, 6, 68⟩,
  ⟨443, 298, 3, 6, 77⟩]

theorem erdos1011PriceS9A4L9Range442Keys : erdos1011PriceS9A4L9Range442Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range442Domain 442 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range442Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range442Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range442 {R J : Nat}
    (hR : 442 ≤ R ∧ R < 444) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range442Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range442Keys erdos1011PriceS9A4L9Range442Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range442
