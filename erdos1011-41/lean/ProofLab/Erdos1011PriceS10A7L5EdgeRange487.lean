import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange487Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange487Table : List Erdos1011PriceWitness := [
  ⟨487, 1, 6, 4, 42⟩,
  ⟨487, 2, 6, 6, 42⟩,
  ⟨487, 4, 6, 4, 42⟩,
  ⟨487, 5, 4, 6, 72⟩,
  ⟨487, 32, 6, 6, 42⟩,
  ⟨487, 33, 4, 6, 72⟩,
  ⟨487, 34, 4, 6, 72⟩,
  ⟨487, 36, 4, 6, 72⟩,
  ⟨487, 37, 4, 6, 88⟩,
  ⟨487, 64, 6, 6, 42⟩,
  ⟨487, 65, 4, 6, 72⟩,
  ⟨487, 66, 4, 6, 72⟩,
  ⟨487, 68, 4, 6, 72⟩,
  ⟨487, 69, 4, 6, 88⟩,
  ⟨487, 96, 4, 6, 72⟩,
  ⟨487, 97, 4, 8, 88⟩,
  ⟨487, 98, 4, 8, 88⟩,
  ⟨487, 100, 4, 8, 88⟩,
  ⟨487, 101, 4, 8, 98⟩,
  ⟨487, 128, 6, 6, 42⟩,
  ⟨487, 129, 4, 6, 72⟩,
  ⟨487, 130, 4, 6, 72⟩,
  ⟨487, 132, 4, 6, 72⟩,
  ⟨487, 133, 4, 6, 88⟩,
  ⟨487, 160, 4, 6, 72⟩,
  ⟨487, 161, 4, 8, 88⟩,
  ⟨487, 162, 4, 8, 88⟩,
  ⟨487, 164, 4, 8, 88⟩,
  ⟨487, 165, 4, 8, 98⟩,
  ⟨487, 192, 4, 6, 72⟩,
  ⟨487, 193, 4, 8, 88⟩,
  ⟨487, 194, 4, 8, 88⟩,
  ⟨487, 196, 4, 8, 88⟩,
  ⟨487, 197, 4, 8, 98⟩,
  ⟨487, 224, 4, 8, 88⟩,
  ⟨487, 225, 4, 10, 100⟩,
  ⟨487, 226, 4, 10, 100⟩,
  ⟨487, 228, 4, 10, 100⟩,
  ⟨487, 229, 4, 10, 104⟩,
  ⟨487, 256, 6, 6, 42⟩,
  ⟨487, 257, 4, 6, 72⟩,
  ⟨487, 258, 4, 6, 72⟩,
  ⟨487, 260, 4, 6, 72⟩,
  ⟨487, 261, 4, 6, 88⟩,
  ⟨487, 288, 4, 6, 72⟩,
  ⟨487, 289, 4, 8, 88⟩,
  ⟨487, 290, 4, 8, 88⟩,
  ⟨487, 292, 4, 8, 88⟩,
  ⟨487, 293, 4, 8, 98⟩,
  ⟨487, 320, 4, 6, 72⟩,
  ⟨487, 321, 4, 8, 88⟩,
  ⟨487, 322, 4, 8, 88⟩,
  ⟨487, 324, 4, 8, 88⟩,
  ⟨487, 325, 4, 8, 98⟩,
  ⟨487, 352, 4, 8, 88⟩,
  ⟨487, 353, 4, 10, 100⟩,
  ⟨487, 354, 4, 10, 100⟩,
  ⟨487, 356, 4, 10, 100⟩,
  ⟨487, 357, 4, 10, 104⟩,
  ⟨487, 384, 4, 6, 72⟩,
  ⟨487, 385, 4, 8, 88⟩,
  ⟨487, 386, 4, 8, 88⟩,
  ⟨487, 388, 4, 8, 88⟩,
  ⟨487, 389, 4, 8, 98⟩,
  ⟨487, 416, 4, 8, 88⟩,
  ⟨487, 417, 4, 10, 100⟩,
  ⟨487, 418, 4, 10, 100⟩,
  ⟨487, 420, 4, 10, 100⟩,
  ⟨487, 421, 4, 10, 104⟩,
  ⟨487, 448, 4, 8, 88⟩,
  ⟨487, 449, 4, 10, 100⟩,
  ⟨487, 450, 4, 10, 100⟩,
  ⟨487, 452, 4, 10, 100⟩,
  ⟨487, 453, 4, 10, 104⟩,
  ⟨487, 480, 4, 10, 100⟩,
  ⟨487, 481, 2, 12, 104⟩,
  ⟨487, 482, 2, 12, 102⟩,
  ⟨487, 484, 2, 12, 104⟩,
  ⟨487, 485, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange487Keys : erdos1011PriceS10A7L5EdgeRange487Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange487Domain 487 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange487Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange487Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange487 {R J : Nat}
    (hR : 487 ≤ R ∧ R < 488) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange487Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange487Keys erdos1011PriceS10A7L5EdgeRange487Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange487
