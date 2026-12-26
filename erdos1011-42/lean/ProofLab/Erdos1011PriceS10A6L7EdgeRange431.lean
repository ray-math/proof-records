import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange431Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange431Table : List Erdos1011PriceWitness := [
  ⟨431, 1, 6, 4, 50⟩,
  ⟨431, 2, 6, 6, 50⟩,
  ⟨431, 4, 6, 6, 50⟩,
  ⟨431, 5, 6, 6, 82⟩,
  ⟨431, 8, 6, 4, 50⟩,
  ⟨431, 9, 6, 6, 80⟩,
  ⟨431, 10, 6, 6, 82⟩,
  ⟨431, 32, 6, 2, 48⟩,
  ⟨431, 33, 6, 4, 80⟩,
  ⟨431, 34, 6, 6, 80⟩,
  ⟨431, 36, 6, 6, 80⟩,
  ⟨431, 37, 6, 6, 102⟩,
  ⟨431, 40, 6, 4, 80⟩,
  ⟨431, 41, 6, 6, 100⟩,
  ⟨431, 42, 6, 6, 102⟩,
  ⟨431, 128, 6, 6, 50⟩,
  ⟨431, 129, 6, 6, 82⟩,
  ⟨431, 130, 5, 8, 82⟩,
  ⟨431, 132, 5, 8, 82⟩,
  ⟨431, 133, 4, 8, 100⟩,
  ⟨431, 136, 6, 6, 82⟩,
  ⟨431, 137, 5, 8, 102⟩,
  ⟨431, 138, 4, 8, 100⟩,
  ⟨431, 160, 6, 6, 80⟩,
  ⟨431, 161, 6, 6, 102⟩,
  ⟨431, 162, 4, 8, 100⟩,
  ⟨431, 164, 4, 8, 100⟩,
  ⟨431, 165, 4, 8, 110⟩,
  ⟨431, 168, 6, 6, 102⟩,
  ⟨431, 169, 5, 8, 112⟩,
  ⟨431, 170, 4, 8, 110⟩,
  ⟨431, 256, 6, 6, 50⟩,
  ⟨431, 257, 6, 6, 82⟩,
  ⟨431, 258, 5, 8, 82⟩,
  ⟨431, 260, 5, 8, 82⟩,
  ⟨431, 261, 4, 8, 100⟩,
  ⟨431, 264, 6, 6, 82⟩,
  ⟨431, 265, 5, 8, 102⟩,
  ⟨431, 266, 4, 8, 100⟩,
  ⟨431, 288, 6, 6, 80⟩,
  ⟨431, 289, 6, 6, 102⟩,
  ⟨431, 290, 4, 8, 100⟩,
  ⟨431, 292, 4, 8, 100⟩,
  ⟨431, 293, 4, 8, 110⟩,
  ⟨431, 296, 6, 6, 102⟩,
  ⟨431, 297, 5, 8, 112⟩,
  ⟨431, 298, 4, 8, 110⟩,
  ⟨431, 384, 4, 8, 82⟩,
  ⟨431, 385, 4, 8, 98⟩,
  ⟨431, 386, 4, 10, 94⟩,
  ⟨431, 388, 4, 10, 94⟩,
  ⟨431, 389, 4, 10, 104⟩,
  ⟨431, 392, 4, 8, 98⟩,
  ⟨431, 393, 4, 8, 108⟩,
  ⟨431, 394, 4, 10, 104⟩,
  ⟨431, 416, 4, 8, 98⟩,
  ⟨431, 417, 4, 8, 108⟩,
  ⟨431, 418, 4, 10, 104⟩,
  ⟨431, 420, 4, 10, 104⟩,
  ⟨431, 421, 4, 10, 108⟩,
  ⟨431, 424, 4, 8, 108⟩,
  ⟨431, 425, 4, 10, 112⟩,
  ⟨431, 426, 4, 10, 108⟩,
  ⟨432, 16, 8, 8, 36⟩,
  ⟨432, 32, 8, 8, 36⟩,
  ⟨432, 128, 8, 8, 36⟩,
  ⟨432, 144, 8, 10, 54⟩,
  ⟨432, 160, 8, 10, 54⟩,
  ⟨432, 256, 8, 8, 36⟩,
  ⟨432, 272, 8, 10, 54⟩,
  ⟨432, 288, 8, 10, 54⟩,
  ⟨432, 384, 8, 10, 54⟩,
  ⟨432, 400, 6, 12, 60⟩,
  ⟨432, 416, 6, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange431Keys : erdos1011PriceS10A6L7EdgeRange431Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange431Domain 431 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange431Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange431Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange431 {R J : Nat}
    (hR : 431 ≤ R ∧ R < 433) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange431Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange431Keys erdos1011PriceS10A6L7EdgeRange431Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange431
