import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange179Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange179Table : List Erdos1011PriceWitness := [
  ⟨179, 1, 8, 8, 40⟩,
  ⟨179, 2, 8, 6, 40⟩,
  ⟨179, 16, 8, 6, 40⟩,
  ⟨179, 18, 6, 8, 64⟩,
  ⟨179, 32, 8, 8, 40⟩,
  ⟨179, 33, 6, 8, 64⟩,
  ⟨179, 34, 6, 8, 64⟩,
  ⟨179, 48, 6, 8, 64⟩,
  ⟨179, 50, 6, 8, 74⟩,
  ⟨179, 128, 8, 8, 40⟩,
  ⟨179, 129, 6, 8, 64⟩,
  ⟨179, 130, 6, 8, 64⟩,
  ⟨179, 144, 6, 8, 64⟩,
  ⟨179, 146, 6, 8, 74⟩,
  ⟨179, 160, 6, 8, 64⟩,
  ⟨179, 161, 6, 10, 74⟩,
  ⟨179, 162, 6, 10, 74⟩,
  ⟨179, 176, 6, 10, 74⟩,
  ⟨179, 178, 6, 10, 74⟩,
  ⟨180, 4, 10, 6, 38⟩,
  ⟨180, 16, 10, 6, 38⟩,
  ⟨180, 20, 8, 8, 56⟩,
  ⟨180, 32, 8, 10, 38⟩,
  ⟨180, 36, 8, 10, 56⟩,
  ⟨180, 48, 8, 10, 56⟩,
  ⟨180, 52, 8, 10, 58⟩,
  ⟨180, 128, 8, 10, 38⟩,
  ⟨180, 132, 8, 10, 56⟩,
  ⟨180, 144, 8, 10, 56⟩,
  ⟨180, 148, 8, 10, 58⟩,
  ⟨180, 160, 6, 10, 52⟩,
  ⟨180, 164, 6, 10, 56⟩,
  ⟨180, 176, 6, 10, 56⟩,
  ⟨180, 180, 0, 12, 48⟩,
  ⟨181, 1, 8, 6, 44⟩,
  ⟨181, 4, 8, 4, 42⟩,
  ⟨181, 5, 8, 6, 68⟩,
  ⟨181, 16, 8, 6, 44⟩,
  ⟨181, 20, 8, 6, 68⟩,
  ⟨181, 32, 8, 8, 44⟩,
  ⟨181, 33, 6, 8, 70⟩,
  ⟨181, 36, 8, 8, 68⟩,
  ⟨181, 37, 6, 8, 80⟩,
  ⟨181, 48, 6, 8, 70⟩,
  ⟨181, 52, 6, 8, 80⟩,
  ⟨181, 128, 8, 8, 44⟩,
  ⟨181, 129, 6, 8, 70⟩,
  ⟨181, 132, 8, 8, 68⟩,
  ⟨181, 133, 6, 8, 80⟩,
  ⟨181, 144, 6, 8, 70⟩,
  ⟨181, 148, 6, 8, 80⟩,
  ⟨181, 160, 6, 10, 62⟩,
  ⟨181, 161, 4, 10, 70⟩,
  ⟨181, 164, 6, 10, 72⟩,
  ⟨181, 165, 4, 10, 72⟩,
  ⟨181, 176, 4, 10, 70⟩,
  ⟨181, 180, 4, 10, 72⟩,
  ⟨182, 2, 8, 6, 44⟩,
  ⟨182, 4, 8, 6, 44⟩,
  ⟨182, 16, 8, 4, 42⟩,
  ⟨182, 18, 8, 6, 68⟩,
  ⟨182, 20, 8, 6, 68⟩,
  ⟨182, 32, 8, 8, 44⟩,
  ⟨182, 34, 6, 8, 70⟩,
  ⟨182, 36, 6, 8, 70⟩,
  ⟨182, 48, 8, 8, 68⟩,
  ⟨182, 50, 6, 8, 80⟩,
  ⟨182, 52, 6, 8, 80⟩,
  ⟨182, 128, 8, 8, 44⟩,
  ⟨182, 130, 6, 8, 70⟩,
  ⟨182, 132, 6, 8, 70⟩,
  ⟨182, 144, 8, 8, 68⟩,
  ⟨182, 146, 6, 8, 80⟩,
  ⟨182, 148, 6, 8, 80⟩,
  ⟨182, 160, 6, 10, 62⟩,
  ⟨182, 162, 4, 10, 70⟩,
  ⟨182, 164, 4, 10, 70⟩,
  ⟨182, 176, 6, 10, 72⟩,
  ⟨182, 178, 4, 10, 72⟩,
  ⟨182, 180, 4, 10, 72⟩]

theorem erdos1011PriceS9A6L5EdgeRange179Keys : erdos1011PriceS9A6L5EdgeRange179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange179Domain 179 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange179Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange179Keys erdos1011PriceS9A6L5EdgeRange179Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange179
