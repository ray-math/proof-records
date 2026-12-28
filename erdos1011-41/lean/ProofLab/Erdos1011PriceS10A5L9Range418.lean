import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range418Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range418Table : List Erdos1011PriceWitness := [
  ⟨418, 2, 8, 8, 36⟩,
  ⟨418, 32, 8, 8, 36⟩,
  ⟨418, 34, 8, 8, 52⟩,
  ⟨418, 128, 8, 8, 36⟩,
  ⟨418, 130, 8, 8, 52⟩,
  ⟨418, 160, 8, 10, 54⟩,
  ⟨418, 162, 8, 10, 56⟩,
  ⟨418, 256, 8, 8, 36⟩,
  ⟨418, 258, 8, 10, 54⟩,
  ⟨418, 288, 8, 8, 52⟩,
  ⟨418, 290, 8, 10, 56⟩,
  ⟨419, 1, 8, 8, 44⟩,
  ⟨419, 2, 8, 8, 44⟩,
  ⟨419, 32, 8, 6, 42⟩,
  ⟨419, 33, 8, 8, 68⟩,
  ⟨419, 34, 8, 8, 68⟩,
  ⟨419, 128, 8, 6, 44⟩,
  ⟨419, 129, 8, 8, 70⟩,
  ⟨419, 130, 8, 8, 68⟩,
  ⟨419, 160, 8, 8, 68⟩,
  ⟨419, 161, 8, 10, 80⟩,
  ⟨419, 162, 8, 8, 78⟩,
  ⟨419, 256, 8, 8, 44⟩,
  ⟨419, 258, 8, 10, 70⟩,
  ⟨419, 288, 8, 8, 68⟩,
  ⟨419, 290, 8, 10, 80⟩,
  ⟨420, 4, 8, 8, 38⟩,
  ⟨420, 32, 8, 8, 38⟩,
  ⟨420, 36, 8, 8, 54⟩,
  ⟨420, 128, 8, 8, 38⟩,
  ⟨420, 132, 8, 8, 56⟩,
  ⟨420, 160, 8, 8, 58⟩,
  ⟨420, 164, 8, 10, 58⟩,
  ⟨420, 256, 8, 10, 36⟩,
  ⟨420, 260, 8, 10, 52⟩,
  ⟨420, 288, 8, 10, 54⟩,
  ⟨420, 292, 8, 10, 54⟩,
  ⟨421, 1, 8, 8, 44⟩,
  ⟨421, 4, 8, 6, 44⟩,
  ⟨421, 5, 8, 8, 70⟩,
  ⟨421, 32, 8, 6, 44⟩,
  ⟨421, 33, 8, 8, 68⟩,
  ⟨421, 36, 8, 6, 68⟩,
  ⟨421, 37, 8, 8, 78⟩,
  ⟨421, 128, 8, 8, 44⟩,
  ⟨421, 129, 8, 8, 68⟩,
  ⟨421, 132, 8, 8, 68⟩,
  ⟨421, 133, 8, 8, 80⟩,
  ⟨421, 160, 8, 8, 70⟩,
  ⟨421, 161, 8, 8, 80⟩,
  ⟨421, 164, 8, 8, 78⟩,
  ⟨421, 165, 8, 10, 76⟩,
  ⟨421, 256, 8, 10, 42⟩,
  ⟨421, 260, 6, 10, 66⟩,
  ⟨421, 288, 6, 10, 66⟩,
  ⟨421, 292, 6, 10, 74⟩,
  ⟨422, 2, 8, 8, 42⟩,
  ⟨422, 4, 8, 8, 42⟩,
  ⟨422, 32, 8, 6, 42⟩,
  ⟨422, 34, 8, 8, 66⟩,
  ⟨422, 36, 6, 8, 66⟩,
  ⟨422, 128, 8, 8, 42⟩,
  ⟨422, 130, 8, 8, 66⟩,
  ⟨422, 132, 6, 8, 66⟩,
  ⟨422, 160, 8, 8, 68⟩,
  ⟨422, 162, 8, 8, 78⟩,
  ⟨422, 164, 6, 10, 74⟩,
  ⟨422, 256, 8, 8, 42⟩,
  ⟨422, 258, 8, 8, 70⟩,
  ⟨422, 260, 6, 8, 66⟩,
  ⟨422, 288, 8, 8, 66⟩,
  ⟨422, 290, 8, 8, 80⟩,
  ⟨422, 292, 6, 8, 72⟩]

theorem erdos1011PriceS10A5L9Range418Keys : erdos1011PriceS10A5L9Range418Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range418Domain 418 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range418Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range418Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range418 {R J : Nat}
    (hR : 418 ≤ R ∧ R < 423) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range418Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range418Keys erdos1011PriceS10A5L9Range418Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range418
