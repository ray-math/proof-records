import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range365Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range365Table : List Erdos1011PriceWitness := [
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
  ⟨365, 96, 6, 10, 84⟩,
  ⟨365, 97, 6, 10, 100⟩,
  ⟨365, 100, 6, 10, 98⟩,
  ⟨365, 101, 6, 10, 102⟩,
  ⟨365, 104, 6, 10, 98⟩,
  ⟨365, 105, 6, 10, 102⟩,
  ⟨365, 256, 8, 8, 54⟩,
  ⟨365, 257, 8, 8, 86⟩,
  ⟨365, 260, 8, 8, 88⟩,
  ⟨365, 261, 8, 8, 106⟩,
  ⟨365, 264, 8, 8, 88⟩,
  ⟨365, 265, 8, 8, 106⟩,
  ⟨365, 288, 6, 10, 84⟩,
  ⟨365, 289, 6, 10, 100⟩,
  ⟨365, 292, 6, 10, 98⟩,
  ⟨365, 293, 6, 10, 102⟩,
  ⟨365, 296, 6, 10, 98⟩,
  ⟨365, 297, 6, 10, 102⟩,
  ⟨365, 320, 6, 10, 84⟩,
  ⟨365, 321, 6, 10, 100⟩,
  ⟨365, 324, 6, 10, 98⟩,
  ⟨365, 325, 6, 10, 102⟩,
  ⟨365, 328, 6, 10, 98⟩,
  ⟨365, 329, 6, 10, 102⟩,
  ⟨365, 352, 4, 10, 88⟩,
  ⟨365, 353, 4, 10, 92⟩,
  ⟨365, 356, 4, 10, 84⟩,
  ⟨365, 357, 4, 10, 80⟩,
  ⟨365, 360, 4, 10, 84⟩,
  ⟨365, 361, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range365Keys : erdos1011PriceS10A5L5Range365Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range365Domain 365 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range365Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range365Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range365 {R J : Nat}
    (hR : 365 ≤ R ∧ R < 366) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range365Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range365Keys erdos1011PriceS10A5L5Range365Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range365
