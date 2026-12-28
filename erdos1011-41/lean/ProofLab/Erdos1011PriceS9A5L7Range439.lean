import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range439Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range439Table : List Erdos1011PriceWitness := [
  ⟨439, 1, 4, 2, 34⟩,
  ⟨439, 2, 4, 4, 34⟩,
  ⟨439, 4, 4, 2, 34⟩,
  ⟨439, 5, 4, 4, 54⟩,
  ⟨439, 16, 4, 2, 34⟩,
  ⟨439, 17, 4, 4, 54⟩,
  ⟨439, 18, 4, 4, 56⟩,
  ⟨439, 20, 4, 4, 56⟩,
  ⟨439, 21, 4, 4, 70⟩,
  ⟨439, 32, 4, 2, 34⟩,
  ⟨439, 33, 4, 4, 56⟩,
  ⟨439, 34, 4, 4, 56⟩,
  ⟨439, 36, 4, 4, 54⟩,
  ⟨439, 37, 4, 4, 70⟩,
  ⟨439, 128, 4, 4, 34⟩,
  ⟨439, 129, 4, 4, 56⟩,
  ⟨439, 130, 3, 6, 54⟩,
  ⟨439, 132, 4, 4, 56⟩,
  ⟨439, 133, 3, 6, 68⟩,
  ⟨439, 144, 4, 4, 56⟩,
  ⟨439, 145, 3, 6, 68⟩,
  ⟨439, 146, 3, 7, 67⟩,
  ⟨439, 148, 3, 6, 71⟩,
  ⟨439, 149, 3, 6, 79⟩,
  ⟨439, 160, 4, 4, 56⟩,
  ⟨439, 161, 3, 6, 71⟩,
  ⟨439, 162, 3, 7, 67⟩,
  ⟨439, 164, 3, 6, 68⟩,
  ⟨439, 165, 3, 6, 79⟩,
  ⟨439, 256, 4, 4, 34⟩,
  ⟨439, 257, 4, 4, 56⟩,
  ⟨439, 258, 3, 6, 54⟩,
  ⟨439, 260, 4, 4, 56⟩,
  ⟨439, 261, 3, 6, 68⟩,
  ⟨439, 272, 4, 4, 56⟩,
  ⟨439, 273, 3, 6, 68⟩,
  ⟨439, 274, 3, 7, 67⟩,
  ⟨439, 276, 3, 6, 71⟩,
  ⟨439, 277, 3, 6, 79⟩,
  ⟨439, 288, 4, 4, 56⟩,
  ⟨439, 289, 3, 6, 71⟩,
  ⟨439, 290, 3, 7, 67⟩,
  ⟨439, 292, 3, 6, 68⟩,
  ⟨439, 293, 3, 6, 79⟩,
  ⟨439, 384, 3, 6, 54⟩,
  ⟨439, 385, 3, 7, 67⟩,
  ⟨439, 386, 2, 8, 62⟩,
  ⟨439, 388, 3, 7, 67⟩,
  ⟨439, 389, 2, 8, 72⟩,
  ⟨439, 400, 2, 8, 66⟩,
  ⟨439, 401, 2, 8, 70⟩,
  ⟨439, 402, 2, 8, 68⟩,
  ⟨439, 404, 2, 8, 74⟩,
  ⟨439, 405, 2, 8, 76⟩,
  ⟨439, 416, 2, 8, 66⟩,
  ⟨439, 417, 2, 8, 74⟩,
  ⟨439, 418, 2, 8, 68⟩,
  ⟨439, 420, 2, 8, 70⟩,
  ⟨439, 421, 2, 8, 76⟩,
  ⟨440, 8, 6, 4, 30⟩,
  ⟨440, 16, 6, 6, 30⟩,
  ⟨440, 32, 6, 4, 30⟩,
  ⟨440, 40, 6, 6, 48⟩,
  ⟨440, 128, 6, 6, 30⟩,
  ⟨440, 136, 6, 6, 50⟩,
  ⟨440, 144, 4, 8, 50⟩,
  ⟨440, 160, 6, 6, 50⟩,
  ⟨440, 168, 4, 8, 60⟩,
  ⟨440, 256, 6, 6, 30⟩,
  ⟨440, 264, 6, 6, 50⟩,
  ⟨440, 272, 4, 8, 50⟩,
  ⟨440, 288, 6, 6, 50⟩,
  ⟨440, 296, 4, 8, 60⟩,
  ⟨440, 384, 4, 8, 50⟩,
  ⟨440, 392, 4, 8, 58⟩,
  ⟨440, 400, 4, 8, 58⟩,
  ⟨440, 416, 4, 8, 58⟩,
  ⟨440, 424, 4, 8, 62⟩]

theorem erdos1011PriceS9A5L7Range439Keys : erdos1011PriceS9A5L7Range439Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range439Domain 439 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range439Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range439Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range439 {R J : Nat}
    (hR : 439 ≤ R ∧ R < 441) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range439Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range439Keys erdos1011PriceS9A5L7Range439Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range439
