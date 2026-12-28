import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange245Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange245Table : List Erdos1011PriceWitness := [
  ⟨245, 1, 8, 6, 54⟩,
  ⟨245, 4, 8, 4, 52⟩,
  ⟨245, 5, 8, 6, 86⟩,
  ⟨245, 16, 8, 6, 54⟩,
  ⟨245, 17, 8, 8, 86⟩,
  ⟨245, 20, 8, 6, 86⟩,
  ⟨245, 21, 8, 8, 104⟩,
  ⟨245, 32, 8, 8, 54⟩,
  ⟨245, 33, 8, 8, 88⟩,
  ⟨245, 36, 8, 8, 86⟩,
  ⟨245, 37, 8, 8, 106⟩,
  ⟨245, 64, 8, 8, 54⟩,
  ⟨245, 68, 8, 8, 86⟩,
  ⟨245, 80, 8, 8, 88⟩,
  ⟨245, 84, 8, 8, 106⟩,
  ⟨245, 128, 8, 8, 54⟩,
  ⟨245, 129, 8, 8, 88⟩,
  ⟨245, 132, 8, 8, 86⟩,
  ⟨245, 133, 8, 8, 106⟩,
  ⟨245, 144, 8, 8, 88⟩,
  ⟨245, 145, 8, 10, 106⟩,
  ⟨245, 148, 8, 8, 106⟩,
  ⟨245, 149, 8, 10, 110⟩,
  ⟨245, 160, 6, 10, 86⟩,
  ⟨245, 161, 6, 10, 102⟩,
  ⟨245, 164, 6, 10, 102⟩,
  ⟨245, 165, 6, 10, 108⟩,
  ⟨245, 192, 6, 10, 86⟩,
  ⟨245, 196, 6, 10, 102⟩,
  ⟨245, 208, 6, 10, 102⟩,
  ⟨245, 212, 6, 10, 108⟩,
  ⟨246, 2, 8, 6, 52⟩,
  ⟨246, 4, 8, 6, 52⟩,
  ⟨246, 16, 8, 6, 52⟩,
  ⟨246, 18, 8, 8, 84⟩,
  ⟨246, 20, 8, 8, 86⟩,
  ⟨246, 32, 8, 8, 52⟩,
  ⟨246, 34, 6, 8, 86⟩,
  ⟨246, 36, 6, 8, 86⟩,
  ⟨246, 64, 8, 6, 52⟩,
  ⟨246, 66, 8, 8, 86⟩,
  ⟨246, 68, 8, 8, 84⟩,
  ⟨246, 80, 8, 8, 84⟩,
  ⟨246, 82, 8, 8, 104⟩,
  ⟨246, 84, 8, 8, 104⟩,
  ⟨246, 128, 8, 8, 52⟩,
  ⟨246, 130, 6, 8, 86⟩,
  ⟨246, 132, 6, 8, 86⟩,
  ⟨246, 144, 6, 8, 86⟩,
  ⟨246, 146, 6, 10, 100⟩,
  ⟨246, 148, 6, 10, 102⟩,
  ⟨246, 160, 6, 10, 78⟩,
  ⟨246, 162, 6, 10, 94⟩,
  ⟨246, 164, 6, 10, 94⟩,
  ⟨246, 192, 6, 8, 86⟩,
  ⟨246, 194, 6, 10, 102⟩,
  ⟨246, 196, 6, 10, 100⟩,
  ⟨246, 208, 6, 10, 100⟩,
  ⟨246, 210, 6, 10, 106⟩,
  ⟨246, 212, 6, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange245Keys : erdos1011PriceS10A6L7EdgeRange245Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange245Domain 245 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange245Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange245Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange245 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange245Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange245Keys erdos1011PriceS10A6L7EdgeRange245Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange245
