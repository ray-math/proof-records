import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange453Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange453Table : List Erdos1011PriceWitness := [
  ⟨453, 1, 8, 6, 44⟩,
  ⟨453, 4, 8, 6, 42⟩,
  ⟨453, 5, 8, 8, 68⟩,
  ⟨453, 64, 8, 8, 44⟩,
  ⟨453, 68, 8, 8, 68⟩,
  ⟨453, 128, 8, 8, 44⟩,
  ⟨453, 129, 8, 8, 70⟩,
  ⟨453, 132, 8, 8, 68⟩,
  ⟨453, 133, 8, 10, 80⟩,
  ⟨453, 192, 8, 10, 70⟩,
  ⟨453, 196, 8, 10, 80⟩,
  ⟨453, 256, 8, 8, 44⟩,
  ⟨453, 257, 8, 8, 70⟩,
  ⟨453, 260, 8, 8, 68⟩,
  ⟨453, 261, 8, 10, 80⟩,
  ⟨453, 320, 8, 10, 70⟩,
  ⟨453, 324, 8, 10, 80⟩,
  ⟨453, 384, 6, 10, 64⟩,
  ⟨453, 385, 6, 10, 74⟩,
  ⟨453, 388, 6, 10, 74⟩,
  ⟨453, 389, 6, 10, 76⟩,
  ⟨453, 448, 6, 10, 74⟩,
  ⟨453, 452, 6, 10, 74⟩,
  ⟨454, 2, 8, 6, 44⟩,
  ⟨454, 4, 8, 8, 44⟩,
  ⟨454, 64, 8, 6, 42⟩,
  ⟨454, 66, 8, 8, 68⟩,
  ⟨454, 68, 8, 8, 68⟩,
  ⟨454, 128, 8, 8, 44⟩,
  ⟨454, 130, 8, 8, 70⟩,
  ⟨454, 132, 8, 10, 70⟩,
  ⟨454, 192, 8, 8, 68⟩,
  ⟨454, 194, 8, 10, 80⟩,
  ⟨454, 196, 8, 10, 80⟩,
  ⟨454, 256, 8, 8, 44⟩,
  ⟨454, 258, 8, 8, 70⟩,
  ⟨454, 260, 8, 10, 70⟩,
  ⟨454, 320, 8, 8, 68⟩,
  ⟨454, 322, 8, 10, 80⟩,
  ⟨454, 324, 8, 10, 80⟩,
  ⟨454, 384, 6, 10, 64⟩,
  ⟨454, 386, 6, 10, 74⟩,
  ⟨454, 388, 6, 10, 74⟩,
  ⟨454, 448, 6, 10, 74⟩,
  ⟨454, 450, 6, 10, 76⟩,
  ⟨454, 452, 6, 10, 74⟩,
  ⟨455, 1, 6, 6, 44⟩,
  ⟨455, 2, 6, 6, 44⟩,
  ⟨455, 4, 6, 6, 44⟩,
  ⟨455, 5, 6, 8, 70⟩,
  ⟨455, 64, 6, 6, 44⟩,
  ⟨455, 66, 6, 8, 70⟩,
  ⟨455, 68, 6, 6, 70⟩,
  ⟨455, 128, 6, 6, 44⟩,
  ⟨455, 129, 6, 8, 70⟩,
  ⟨455, 130, 6, 8, 70⟩,
  ⟨455, 132, 6, 8, 70⟩,
  ⟨455, 133, 6, 8, 88⟩,
  ⟨455, 192, 6, 8, 70⟩,
  ⟨455, 194, 6, 8, 88⟩,
  ⟨455, 196, 6, 8, 86⟩,
  ⟨455, 256, 6, 6, 44⟩,
  ⟨455, 257, 6, 8, 70⟩,
  ⟨455, 258, 6, 8, 70⟩,
  ⟨455, 260, 6, 8, 70⟩,
  ⟨455, 261, 6, 8, 88⟩,
  ⟨455, 320, 6, 8, 70⟩,
  ⟨455, 322, 6, 8, 88⟩,
  ⟨455, 324, 6, 8, 86⟩,
  ⟨455, 384, 6, 8, 70⟩,
  ⟨455, 385, 4, 10, 88⟩,
  ⟨455, 386, 4, 10, 88⟩,
  ⟨455, 388, 6, 8, 88⟩,
  ⟨455, 389, 4, 10, 94⟩,
  ⟨455, 448, 6, 8, 88⟩,
  ⟨455, 450, 4, 10, 94⟩,
  ⟨455, 452, 6, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange453Keys : erdos1011PriceS10A6L7EdgeRange453Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange453Domain 453 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange453Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange453Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange453 {R J : Nat}
    (hR : 453 ≤ R ∧ R < 456) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange453Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange453Keys erdos1011PriceS10A6L7EdgeRange453Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange453
