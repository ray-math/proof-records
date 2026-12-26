import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange448Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange448Table : List Erdos1011PriceWitness := [
  ⟨448, 64, 10, 10, 30⟩,
  ⟨448, 128, 10, 10, 30⟩,
  ⟨448, 192, 10, 12, 44⟩,
  ⟨448, 256, 10, 10, 30⟩,
  ⟨448, 320, 10, 12, 44⟩,
  ⟨448, 384, 10, 12, 44⟩,
  ⟨448, 448, 0, 14, 42⟩,
  ⟨449, 1, 10, 8, 38⟩,
  ⟨449, 64, 10, 10, 40⟩,
  ⟨449, 65, 10, 10, 60⟩,
  ⟨449, 128, 10, 10, 40⟩,
  ⟨449, 129, 10, 10, 60⟩,
  ⟨449, 192, 8, 12, 62⟩,
  ⟨449, 193, 8, 12, 66⟩,
  ⟨449, 256, 10, 10, 40⟩,
  ⟨449, 257, 10, 10, 60⟩,
  ⟨449, 320, 8, 12, 62⟩,
  ⟨449, 321, 8, 12, 66⟩,
  ⟨449, 384, 8, 12, 62⟩,
  ⟨449, 385, 8, 12, 66⟩,
  ⟨449, 448, 6, 12, 64⟩,
  ⟨449, 449, 0, 14, 56⟩,
  ⟨450, 2, 10, 8, 38⟩,
  ⟨450, 64, 10, 10, 40⟩,
  ⟨450, 66, 10, 10, 60⟩,
  ⟨450, 128, 10, 10, 40⟩,
  ⟨450, 130, 10, 10, 60⟩,
  ⟨450, 192, 8, 12, 62⟩,
  ⟨450, 194, 8, 12, 66⟩,
  ⟨450, 256, 10, 10, 40⟩,
  ⟨450, 258, 10, 10, 60⟩,
  ⟨450, 320, 8, 12, 62⟩,
  ⟨450, 322, 8, 12, 66⟩,
  ⟨450, 384, 8, 12, 62⟩,
  ⟨450, 386, 8, 12, 66⟩,
  ⟨450, 448, 6, 12, 64⟩,
  ⟨450, 450, 0, 14, 56⟩,
  ⟨451, 1, 8, 8, 46⟩,
  ⟨451, 2, 8, 8, 46⟩,
  ⟨451, 64, 8, 8, 46⟩,
  ⟨451, 65, 8, 10, 72⟩,
  ⟨451, 66, 8, 10, 72⟩,
  ⟨451, 128, 8, 8, 46⟩,
  ⟨451, 129, 8, 10, 72⟩,
  ⟨451, 130, 8, 10, 72⟩,
  ⟨451, 192, 8, 10, 72⟩,
  ⟨451, 193, 8, 10, 86⟩,
  ⟨451, 194, 8, 10, 86⟩,
  ⟨451, 256, 8, 8, 46⟩,
  ⟨451, 257, 8, 10, 72⟩,
  ⟨451, 258, 8, 10, 72⟩,
  ⟨451, 320, 8, 10, 72⟩,
  ⟨451, 321, 8, 10, 86⟩,
  ⟨451, 322, 8, 10, 86⟩,
  ⟨451, 384, 8, 10, 72⟩,
  ⟨451, 385, 8, 10, 86⟩,
  ⟨451, 386, 8, 10, 86⟩,
  ⟨451, 448, 6, 12, 82⟩,
  ⟨451, 449, 6, 12, 82⟩,
  ⟨451, 450, 6, 12, 82⟩,
  ⟨452, 4, 10, 8, 38⟩,
  ⟨452, 64, 10, 10, 40⟩,
  ⟨452, 68, 10, 10, 60⟩,
  ⟨452, 128, 10, 10, 40⟩,
  ⟨452, 132, 10, 10, 60⟩,
  ⟨452, 192, 8, 12, 62⟩,
  ⟨452, 196, 8, 12, 66⟩,
  ⟨452, 256, 10, 10, 40⟩,
  ⟨452, 260, 10, 10, 60⟩,
  ⟨452, 320, 8, 12, 62⟩,
  ⟨452, 324, 8, 12, 66⟩,
  ⟨452, 384, 8, 12, 62⟩,
  ⟨452, 388, 8, 12, 66⟩,
  ⟨452, 448, 6, 12, 64⟩,
  ⟨452, 452, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange448Keys : erdos1011PriceS10A7L5EdgeRange448Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange448Domain 448 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange448Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange448Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange448 {R J : Nat}
    (hR : 448 ≤ R ∧ R < 453) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange448Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange448Keys erdos1011PriceS10A7L5EdgeRange448Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange448
