import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange245Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange245Table : List Erdos1011PriceWitness := [
  ⟨245, 1, 8, 6, 54⟩,
  ⟨245, 4, 8, 4, 52⟩,
  ⟨245, 5, 8, 6, 86⟩,
  ⟨245, 16, 8, 6, 54⟩,
  ⟨245, 20, 8, 6, 86⟩,
  ⟨245, 32, 8, 8, 54⟩,
  ⟨245, 33, 8, 8, 88⟩,
  ⟨245, 36, 8, 8, 86⟩,
  ⟨245, 37, 8, 8, 106⟩,
  ⟨245, 48, 8, 8, 88⟩,
  ⟨245, 52, 8, 8, 106⟩,
  ⟨245, 64, 8, 8, 54⟩,
  ⟨245, 65, 8, 8, 88⟩,
  ⟨245, 68, 8, 8, 86⟩,
  ⟨245, 69, 8, 8, 106⟩,
  ⟨245, 80, 8, 8, 88⟩,
  ⟨245, 84, 8, 8, 106⟩,
  ⟨245, 96, 6, 10, 86⟩,
  ⟨245, 97, 6, 10, 102⟩,
  ⟨245, 100, 6, 10, 102⟩,
  ⟨245, 101, 6, 10, 108⟩,
  ⟨245, 112, 6, 10, 102⟩,
  ⟨245, 116, 6, 10, 108⟩,
  ⟨245, 128, 8, 8, 54⟩,
  ⟨245, 129, 8, 8, 88⟩,
  ⟨245, 132, 8, 8, 86⟩,
  ⟨245, 133, 8, 8, 106⟩,
  ⟨245, 144, 8, 8, 88⟩,
  ⟨245, 148, 8, 8, 106⟩,
  ⟨245, 160, 6, 10, 86⟩,
  ⟨245, 161, 6, 10, 102⟩,
  ⟨245, 164, 6, 10, 102⟩,
  ⟨245, 165, 6, 10, 108⟩,
  ⟨245, 176, 6, 10, 102⟩,
  ⟨245, 180, 6, 10, 108⟩,
  ⟨245, 192, 6, 10, 86⟩,
  ⟨245, 193, 6, 10, 102⟩,
  ⟨245, 196, 6, 10, 102⟩,
  ⟨245, 197, 6, 10, 108⟩,
  ⟨245, 208, 6, 10, 102⟩,
  ⟨245, 212, 6, 10, 108⟩,
  ⟨245, 224, 4, 12, 96⟩,
  ⟨245, 225, 4, 12, 96⟩,
  ⟨245, 228, 4, 12, 102⟩,
  ⟨245, 229, 4, 12, 96⟩,
  ⟨245, 240, 4, 12, 96⟩,
  ⟨245, 244, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange245Keys : erdos1011PriceS10A7L5EdgeRange245Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange245Domain 245 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange245Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange245Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange245 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 246) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange245Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange245Keys erdos1011PriceS10A7L5EdgeRange245Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange245
