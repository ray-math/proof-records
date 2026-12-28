import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange246Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange246Table : List Erdos1011PriceWitness := [
  ⟨246, 2, 8, 6, 54⟩,
  ⟨246, 4, 8, 6, 54⟩,
  ⟨246, 16, 8, 4, 52⟩,
  ⟨246, 18, 8, 6, 86⟩,
  ⟨246, 20, 8, 6, 86⟩,
  ⟨246, 32, 8, 8, 54⟩,
  ⟨246, 34, 8, 8, 88⟩,
  ⟨246, 36, 8, 8, 88⟩,
  ⟨246, 48, 8, 8, 86⟩,
  ⟨246, 50, 8, 8, 106⟩,
  ⟨246, 52, 8, 8, 106⟩,
  ⟨246, 64, 8, 8, 54⟩,
  ⟨246, 66, 8, 8, 88⟩,
  ⟨246, 68, 8, 8, 88⟩,
  ⟨246, 80, 8, 8, 86⟩,
  ⟨246, 82, 8, 8, 106⟩,
  ⟨246, 84, 8, 8, 106⟩,
  ⟨246, 96, 6, 10, 86⟩,
  ⟨246, 98, 6, 10, 102⟩,
  ⟨246, 100, 6, 10, 102⟩,
  ⟨246, 112, 6, 10, 102⟩,
  ⟨246, 114, 6, 10, 108⟩,
  ⟨246, 116, 6, 10, 108⟩,
  ⟨246, 128, 8, 8, 54⟩,
  ⟨246, 130, 8, 8, 88⟩,
  ⟨246, 132, 8, 8, 88⟩,
  ⟨246, 144, 8, 8, 86⟩,
  ⟨246, 146, 8, 8, 106⟩,
  ⟨246, 148, 8, 8, 106⟩,
  ⟨246, 160, 6, 10, 86⟩,
  ⟨246, 162, 6, 10, 102⟩,
  ⟨246, 164, 6, 10, 102⟩,
  ⟨246, 176, 6, 10, 102⟩,
  ⟨246, 178, 6, 10, 108⟩,
  ⟨246, 180, 6, 10, 108⟩,
  ⟨246, 192, 6, 10, 86⟩,
  ⟨246, 194, 6, 10, 102⟩,
  ⟨246, 196, 6, 10, 102⟩,
  ⟨246, 208, 6, 10, 102⟩,
  ⟨246, 210, 6, 10, 108⟩,
  ⟨246, 212, 6, 10, 108⟩,
  ⟨246, 224, 4, 12, 96⟩,
  ⟨246, 226, 4, 12, 96⟩,
  ⟨246, 228, 4, 12, 96⟩,
  ⟨246, 240, 4, 12, 102⟩,
  ⟨246, 242, 4, 12, 96⟩,
  ⟨246, 244, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange246Keys : erdos1011PriceS10A7L5EdgeRange246Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange246Domain 246 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange246Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange246Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange246 {R J : Nat}
    (hR : 246 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange246Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange246Keys erdos1011PriceS10A7L5EdgeRange246Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange246
