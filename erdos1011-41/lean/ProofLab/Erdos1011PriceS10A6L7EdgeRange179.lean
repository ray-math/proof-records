import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange179Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange179Table : List Erdos1011PriceWitness := [
  ⟨179, 1, 8, 8, 48⟩,
  ⟨179, 2, 8, 8, 48⟩,
  ⟨179, 16, 8, 8, 48⟩,
  ⟨179, 17, 8, 8, 74⟩,
  ⟨179, 18, 8, 10, 72⟩,
  ⟨179, 32, 8, 8, 48⟩,
  ⟨179, 33, 8, 8, 76⟩,
  ⟨179, 34, 8, 8, 74⟩,
  ⟨179, 128, 8, 10, 46⟩,
  ⟨179, 129, 8, 10, 72⟩,
  ⟨179, 130, 8, 10, 72⟩,
  ⟨179, 144, 8, 10, 72⟩,
  ⟨179, 145, 8, 10, 84⟩,
  ⟨179, 146, 6, 10, 80⟩,
  ⟨179, 160, 8, 10, 72⟩,
  ⟨179, 161, 8, 10, 86⟩,
  ⟨179, 162, 8, 10, 84⟩,
  ⟨180, 4, 10, 8, 40⟩,
  ⟨180, 16, 10, 8, 42⟩,
  ⟨180, 20, 10, 10, 62⟩,
  ⟨180, 32, 10, 10, 42⟩,
  ⟨180, 36, 10, 10, 62⟩,
  ⟨180, 128, 8, 10, 42⟩,
  ⟨180, 132, 8, 10, 60⟩,
  ⟨180, 144, 8, 10, 60⟩,
  ⟨180, 148, 8, 12, 64⟩,
  ⟨180, 160, 8, 12, 58⟩,
  ⟨180, 164, 8, 12, 62⟩,
  ⟨181, 1, 10, 6, 50⟩,
  ⟨181, 4, 10, 6, 50⟩,
  ⟨181, 5, 10, 8, 78⟩,
  ⟨181, 16, 10, 8, 52⟩,
  ⟨181, 17, 10, 8, 80⟩,
  ⟨181, 20, 10, 8, 82⟩,
  ⟨181, 21, 10, 8, 92⟩,
  ⟨181, 32, 10, 8, 52⟩,
  ⟨181, 33, 10, 8, 82⟩,
  ⟨181, 36, 10, 8, 80⟩,
  ⟨181, 37, 10, 8, 92⟩,
  ⟨181, 128, 8, 10, 48⟩,
  ⟨181, 129, 8, 10, 74⟩,
  ⟨181, 132, 8, 10, 74⟩,
  ⟨181, 133, 8, 10, 84⟩,
  ⟨181, 144, 8, 10, 74⟩,
  ⟨181, 145, 6, 10, 84⟩,
  ⟨181, 148, 6, 10, 86⟩,
  ⟨181, 149, 8, 10, 82⟩,
  ⟨181, 160, 8, 10, 74⟩,
  ⟨181, 161, 6, 10, 86⟩,
  ⟨181, 164, 6, 10, 84⟩,
  ⟨181, 165, 8, 10, 82⟩,
  ⟨182, 2, 8, 8, 48⟩,
  ⟨182, 4, 8, 8, 48⟩,
  ⟨182, 16, 8, 8, 48⟩,
  ⟨182, 18, 8, 8, 74⟩,
  ⟨182, 20, 8, 8, 76⟩,
  ⟨182, 32, 8, 8, 48⟩,
  ⟨182, 34, 8, 10, 72⟩,
  ⟨182, 36, 8, 8, 74⟩,
  ⟨182, 128, 8, 10, 46⟩,
  ⟨182, 130, 8, 10, 72⟩,
  ⟨182, 132, 8, 10, 72⟩,
  ⟨182, 144, 8, 10, 72⟩,
  ⟨182, 146, 8, 10, 84⟩,
  ⟨182, 148, 8, 10, 86⟩,
  ⟨182, 160, 8, 10, 72⟩,
  ⟨182, 162, 6, 10, 80⟩,
  ⟨182, 164, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange179Keys : erdos1011PriceS10A6L7EdgeRange179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange179Domain 179 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange179Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange179Keys erdos1011PriceS10A6L7EdgeRange179Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange179
