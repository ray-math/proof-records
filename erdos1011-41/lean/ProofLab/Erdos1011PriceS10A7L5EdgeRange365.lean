import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange365Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange365Table : List Erdos1011PriceWitness := [
  ⟨365, 1, 8, 4, 52⟩,
  ⟨365, 4, 8, 6, 54⟩,
  ⟨365, 5, 8, 6, 86⟩,
  ⟨365, 8, 8, 6, 54⟩,
  ⟨365, 9, 8, 6, 86⟩,
  ⟨365, 32, 8, 8, 54⟩,
  ⟨365, 33, 8, 8, 86⟩,
  ⟨365, 36, 8, 8, 88⟩,
  ⟨365, 37, 8, 8, 106⟩,
  ⟨365, 40, 8, 8, 88⟩,
  ⟨365, 41, 8, 8, 106⟩,
  ⟨365, 64, 8, 8, 54⟩,
  ⟨365, 65, 8, 8, 86⟩,
  ⟨365, 68, 8, 8, 88⟩,
  ⟨365, 69, 8, 8, 106⟩,
  ⟨365, 72, 8, 8, 88⟩,
  ⟨365, 73, 8, 8, 106⟩,
  ⟨365, 96, 6, 10, 86⟩,
  ⟨365, 97, 6, 10, 102⟩,
  ⟨365, 100, 6, 10, 102⟩,
  ⟨365, 101, 6, 10, 108⟩,
  ⟨365, 104, 6, 10, 102⟩,
  ⟨365, 105, 6, 10, 108⟩,
  ⟨365, 256, 8, 8, 54⟩,
  ⟨365, 257, 8, 8, 86⟩,
  ⟨365, 260, 8, 8, 88⟩,
  ⟨365, 261, 8, 8, 106⟩,
  ⟨365, 264, 8, 8, 88⟩,
  ⟨365, 265, 8, 8, 106⟩,
  ⟨365, 288, 6, 10, 86⟩,
  ⟨365, 289, 6, 10, 102⟩,
  ⟨365, 292, 6, 10, 102⟩,
  ⟨365, 293, 6, 10, 108⟩,
  ⟨365, 296, 6, 10, 102⟩,
  ⟨365, 297, 6, 10, 108⟩,
  ⟨365, 320, 6, 10, 86⟩,
  ⟨365, 321, 6, 10, 102⟩,
  ⟨365, 324, 6, 10, 102⟩,
  ⟨365, 325, 6, 10, 108⟩,
  ⟨365, 328, 6, 10, 102⟩,
  ⟨365, 329, 6, 10, 108⟩,
  ⟨365, 352, 4, 12, 96⟩,
  ⟨365, 353, 4, 12, 102⟩,
  ⟨365, 356, 4, 12, 96⟩,
  ⟨365, 357, 4, 12, 96⟩,
  ⟨365, 360, 4, 12, 96⟩,
  ⟨365, 361, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange365Keys : erdos1011PriceS10A7L5EdgeRange365Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange365Domain 365 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange365Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange365Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange365 {R J : Nat}
    (hR : 365 ≤ R ∧ R < 366) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange365Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange365Keys erdos1011PriceS10A7L5EdgeRange365Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange365
