import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange483Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange483Table : List Erdos1011PriceWitness := [
  ⟨483, 1, 6, 6, 44⟩,
  ⟨483, 2, 6, 6, 44⟩,
  ⟨483, 32, 6, 6, 44⟩,
  ⟨483, 33, 6, 8, 70⟩,
  ⟨483, 34, 6, 6, 70⟩,
  ⟨483, 64, 6, 6, 44⟩,
  ⟨483, 66, 6, 8, 70⟩,
  ⟨483, 128, 6, 6, 44⟩,
  ⟨483, 129, 6, 8, 70⟩,
  ⟨483, 130, 6, 8, 70⟩,
  ⟨483, 160, 6, 8, 70⟩,
  ⟨483, 161, 6, 8, 88⟩,
  ⟨483, 162, 6, 8, 86⟩,
  ⟨483, 192, 6, 8, 70⟩,
  ⟨483, 194, 6, 8, 88⟩,
  ⟨483, 256, 6, 6, 44⟩,
  ⟨483, 257, 6, 8, 70⟩,
  ⟨483, 258, 6, 8, 70⟩,
  ⟨483, 288, 6, 8, 70⟩,
  ⟨483, 289, 6, 8, 88⟩,
  ⟨483, 290, 6, 8, 86⟩,
  ⟨483, 320, 6, 8, 70⟩,
  ⟨483, 322, 6, 8, 88⟩,
  ⟨483, 384, 6, 8, 70⟩,
  ⟨483, 385, 4, 10, 88⟩,
  ⟨483, 386, 6, 8, 88⟩,
  ⟨483, 416, 6, 8, 88⟩,
  ⟨483, 417, 4, 10, 94⟩,
  ⟨483, 418, 6, 10, 94⟩,
  ⟨483, 448, 4, 10, 88⟩,
  ⟨483, 450, 4, 10, 94⟩,
  ⟨484, 4, 8, 6, 40⟩,
  ⟨484, 32, 8, 8, 40⟩,
  ⟨484, 36, 8, 8, 64⟩,
  ⟨484, 64, 8, 8, 40⟩,
  ⟨484, 68, 8, 8, 64⟩,
  ⟨484, 128, 8, 8, 40⟩,
  ⟨484, 132, 8, 8, 66⟩,
  ⟨484, 160, 8, 8, 68⟩,
  ⟨484, 164, 6, 10, 78⟩,
  ⟨484, 192, 8, 8, 68⟩,
  ⟨484, 196, 6, 10, 78⟩,
  ⟨484, 256, 8, 8, 40⟩,
  ⟨484, 260, 8, 8, 66⟩,
  ⟨484, 288, 8, 8, 68⟩,
  ⟨484, 292, 6, 10, 78⟩,
  ⟨484, 320, 8, 8, 68⟩,
  ⟨484, 324, 6, 10, 78⟩,
  ⟨484, 384, 6, 10, 66⟩,
  ⟨484, 388, 6, 10, 76⟩,
  ⟨484, 416, 6, 10, 76⟩,
  ⟨484, 420, 6, 10, 76⟩,
  ⟨484, 448, 6, 10, 76⟩,
  ⟨484, 452, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange483Keys : erdos1011PriceS10A6L7EdgeRange483Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange483Domain 483 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange483Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange483Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange483 {R J : Nat}
    (hR : 483 ≤ R ∧ R < 485) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange483Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange483Keys erdos1011PriceS10A6L7EdgeRange483Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange483
