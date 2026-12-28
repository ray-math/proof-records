import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange179Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange179Table : List Erdos1011PriceWitness := [
  ⟨179, 1, 10, 10, 50⟩,
  ⟨179, 2, 10, 8, 50⟩,
  ⟨179, 16, 10, 8, 50⟩,
  ⟨179, 18, 8, 10, 80⟩,
  ⟨179, 32, 10, 10, 50⟩,
  ⟨179, 33, 8, 10, 80⟩,
  ⟨179, 34, 8, 10, 80⟩,
  ⟨179, 48, 8, 10, 80⟩,
  ⟨179, 50, 8, 10, 92⟩,
  ⟨179, 128, 10, 10, 50⟩,
  ⟨179, 129, 8, 10, 80⟩,
  ⟨179, 130, 8, 10, 80⟩,
  ⟨179, 144, 8, 10, 80⟩,
  ⟨179, 146, 8, 10, 92⟩,
  ⟨179, 160, 8, 10, 80⟩,
  ⟨179, 161, 8, 12, 92⟩,
  ⟨179, 162, 8, 12, 92⟩,
  ⟨179, 176, 8, 12, 92⟩,
  ⟨179, 178, 8, 12, 90⟩,
  ⟨180, 4, 10, 8, 48⟩,
  ⟨180, 16, 10, 8, 48⟩,
  ⟨180, 20, 10, 10, 68⟩,
  ⟨180, 32, 10, 12, 46⟩,
  ⟨180, 36, 10, 12, 68⟩,
  ⟨180, 48, 10, 12, 68⟩,
  ⟨180, 52, 10, 12, 70⟩,
  ⟨180, 128, 10, 12, 46⟩,
  ⟨180, 132, 10, 12, 68⟩,
  ⟨180, 144, 10, 12, 68⟩,
  ⟨180, 148, 10, 12, 70⟩,
  ⟨180, 160, 8, 12, 64⟩,
  ⟨180, 164, 8, 12, 68⟩,
  ⟨180, 176, 8, 12, 68⟩,
  ⟨180, 180, 0, 14, 56⟩,
  ⟨181, 1, 10, 8, 54⟩,
  ⟨181, 4, 10, 6, 52⟩,
  ⟨181, 5, 10, 8, 84⟩,
  ⟨181, 16, 10, 8, 54⟩,
  ⟨181, 20, 10, 8, 84⟩,
  ⟨181, 32, 10, 10, 54⟩,
  ⟨181, 33, 10, 10, 86⟩,
  ⟨181, 36, 10, 10, 84⟩,
  ⟨181, 37, 10, 10, 98⟩,
  ⟨181, 48, 10, 10, 86⟩,
  ⟨181, 52, 10, 10, 98⟩,
  ⟨181, 128, 10, 10, 54⟩,
  ⟨181, 129, 10, 10, 86⟩,
  ⟨181, 132, 10, 10, 84⟩,
  ⟨181, 133, 10, 10, 98⟩,
  ⟨181, 144, 10, 10, 86⟩,
  ⟨181, 148, 10, 10, 98⟩,
  ⟨181, 160, 8, 12, 78⟩,
  ⟨181, 161, 6, 12, 90⟩,
  ⟨181, 164, 8, 12, 90⟩,
  ⟨181, 165, 8, 12, 88⟩,
  ⟨181, 176, 6, 12, 90⟩,
  ⟨181, 180, 8, 12, 88⟩,
  ⟨182, 2, 10, 8, 54⟩,
  ⟨182, 4, 10, 8, 54⟩,
  ⟨182, 16, 10, 6, 52⟩,
  ⟨182, 18, 10, 8, 84⟩,
  ⟨182, 20, 10, 8, 84⟩,
  ⟨182, 32, 10, 10, 54⟩,
  ⟨182, 34, 10, 10, 86⟩,
  ⟨182, 36, 10, 10, 86⟩,
  ⟨182, 48, 10, 10, 84⟩,
  ⟨182, 50, 10, 10, 98⟩,
  ⟨182, 52, 10, 10, 98⟩,
  ⟨182, 128, 10, 10, 54⟩,
  ⟨182, 130, 10, 10, 86⟩,
  ⟨182, 132, 10, 10, 86⟩,
  ⟨182, 144, 10, 10, 84⟩,
  ⟨182, 146, 10, 10, 98⟩,
  ⟨182, 148, 10, 10, 98⟩,
  ⟨182, 160, 8, 12, 78⟩,
  ⟨182, 162, 6, 12, 90⟩,
  ⟨182, 164, 6, 12, 90⟩,
  ⟨182, 176, 8, 12, 90⟩,
  ⟨182, 178, 8, 12, 88⟩,
  ⟨182, 180, 8, 12, 88⟩]

theorem erdos1011PriceS10A7L5EdgeRange179Keys : erdos1011PriceS10A7L5EdgeRange179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange179Domain 179 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange179Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange179Keys erdos1011PriceS10A7L5EdgeRange179Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange179
