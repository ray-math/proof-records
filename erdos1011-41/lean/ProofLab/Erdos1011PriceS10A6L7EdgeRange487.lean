import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange487Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange487Table : List Erdos1011PriceWitness := [
  ⟨487, 1, 6, 6, 42⟩,
  ⟨487, 2, 6, 6, 42⟩,
  ⟨487, 4, 6, 4, 42⟩,
  ⟨487, 5, 4, 6, 72⟩,
  ⟨487, 32, 6, 4, 42⟩,
  ⟨487, 33, 4, 6, 72⟩,
  ⟨487, 34, 4, 6, 72⟩,
  ⟨487, 36, 4, 6, 72⟩,
  ⟨487, 37, 4, 6, 88⟩,
  ⟨487, 64, 6, 6, 42⟩,
  ⟨487, 66, 4, 6, 72⟩,
  ⟨487, 68, 4, 6, 72⟩,
  ⟨487, 128, 6, 6, 42⟩,
  ⟨487, 129, 4, 6, 72⟩,
  ⟨487, 130, 4, 6, 72⟩,
  ⟨487, 132, 4, 6, 72⟩,
  ⟨487, 133, 4, 8, 88⟩,
  ⟨487, 160, 4, 6, 72⟩,
  ⟨487, 161, 4, 8, 88⟩,
  ⟨487, 162, 4, 8, 88⟩,
  ⟨487, 164, 4, 6, 88⟩,
  ⟨487, 165, 4, 8, 98⟩,
  ⟨487, 192, 4, 6, 72⟩,
  ⟨487, 194, 4, 8, 88⟩,
  ⟨487, 196, 4, 8, 88⟩,
  ⟨487, 256, 6, 6, 42⟩,
  ⟨487, 257, 4, 6, 72⟩,
  ⟨487, 258, 4, 6, 72⟩,
  ⟨487, 260, 4, 6, 72⟩,
  ⟨487, 261, 4, 8, 88⟩,
  ⟨487, 288, 4, 6, 72⟩,
  ⟨487, 289, 4, 8, 88⟩,
  ⟨487, 290, 4, 8, 88⟩,
  ⟨487, 292, 4, 6, 88⟩,
  ⟨487, 293, 4, 8, 98⟩,
  ⟨487, 320, 4, 6, 72⟩,
  ⟨487, 322, 4, 8, 88⟩,
  ⟨487, 324, 4, 8, 88⟩,
  ⟨487, 384, 4, 6, 72⟩,
  ⟨487, 385, 4, 8, 88⟩,
  ⟨487, 386, 4, 8, 88⟩,
  ⟨487, 388, 4, 8, 88⟩,
  ⟨487, 389, 4, 10, 100⟩,
  ⟨487, 416, 4, 8, 88⟩,
  ⟨487, 417, 4, 10, 100⟩,
  ⟨487, 418, 4, 10, 100⟩,
  ⟨487, 420, 4, 8, 98⟩,
  ⟨487, 421, 4, 10, 104⟩,
  ⟨487, 448, 4, 8, 88⟩,
  ⟨487, 450, 4, 10, 100⟩,
  ⟨487, 452, 4, 10, 100⟩,
  ⟨488, 8, 8, 6, 42⟩,
  ⟨488, 32, 8, 6, 44⟩,
  ⟨488, 40, 8, 8, 68⟩,
  ⟨488, 64, 8, 8, 44⟩,
  ⟨488, 72, 8, 8, 68⟩,
  ⟨488, 128, 8, 8, 44⟩,
  ⟨488, 136, 8, 8, 68⟩,
  ⟨488, 160, 8, 8, 70⟩,
  ⟨488, 168, 8, 10, 80⟩,
  ⟨488, 192, 8, 10, 70⟩,
  ⟨488, 200, 8, 10, 80⟩,
  ⟨488, 256, 8, 8, 44⟩,
  ⟨488, 264, 8, 8, 68⟩,
  ⟨488, 288, 8, 8, 70⟩,
  ⟨488, 296, 8, 10, 80⟩,
  ⟨488, 320, 8, 10, 70⟩,
  ⟨488, 328, 8, 10, 80⟩,
  ⟨488, 384, 6, 10, 64⟩,
  ⟨488, 392, 6, 10, 74⟩,
  ⟨488, 416, 6, 10, 74⟩,
  ⟨488, 424, 6, 10, 76⟩,
  ⟨488, 448, 6, 10, 74⟩,
  ⟨488, 456, 6, 10, 74⟩]

theorem erdos1011PriceS10A6L7EdgeRange487Keys : erdos1011PriceS10A6L7EdgeRange487Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange487Domain 487 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange487Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange487Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange487 {R J : Nat}
    (hR : 487 ≤ R ∧ R < 489) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange487Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange487Keys erdos1011PriceS10A6L7EdgeRange487Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange487
