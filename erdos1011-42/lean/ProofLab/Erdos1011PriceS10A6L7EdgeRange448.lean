import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange448Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange448Table : List Erdos1011PriceWitness := [
  ⟨448, 64, 10, 8, 28⟩,
  ⟨448, 128, 10, 10, 30⟩,
  ⟨448, 192, 10, 10, 40⟩,
  ⟨448, 256, 10, 10, 30⟩,
  ⟨448, 320, 10, 10, 40⟩,
  ⟨448, 384, 8, 12, 40⟩,
  ⟨448, 448, 0, 12, 36⟩,
  ⟨449, 1, 8, 8, 36⟩,
  ⟨449, 64, 8, 8, 36⟩,
  ⟨449, 128, 8, 8, 36⟩,
  ⟨449, 129, 8, 10, 54⟩,
  ⟨449, 192, 8, 10, 54⟩,
  ⟨449, 256, 8, 8, 36⟩,
  ⟨449, 257, 8, 10, 54⟩,
  ⟨449, 320, 8, 10, 54⟩,
  ⟨449, 384, 8, 10, 54⟩,
  ⟨449, 385, 6, 12, 60⟩,
  ⟨449, 448, 6, 12, 60⟩,
  ⟨450, 2, 10, 6, 38⟩,
  ⟨450, 64, 10, 6, 38⟩,
  ⟨450, 66, 10, 8, 56⟩,
  ⟨450, 128, 8, 10, 40⟩,
  ⟨450, 130, 8, 10, 58⟩,
  ⟨450, 192, 8, 10, 58⟩,
  ⟨450, 194, 8, 10, 60⟩,
  ⟨450, 256, 8, 10, 40⟩,
  ⟨450, 258, 8, 10, 58⟩,
  ⟨450, 320, 8, 10, 58⟩,
  ⟨450, 322, 8, 10, 60⟩,
  ⟨450, 384, 6, 12, 52⟩,
  ⟨450, 386, 6, 12, 56⟩,
  ⟨450, 448, 6, 12, 56⟩,
  ⟨450, 450, 0, 12, 48⟩,
  ⟨451, 1, 8, 8, 40⟩,
  ⟨451, 2, 8, 6, 40⟩,
  ⟨451, 64, 8, 6, 40⟩,
  ⟨451, 66, 8, 8, 64⟩,
  ⟨451, 128, 8, 8, 40⟩,
  ⟨451, 129, 6, 10, 66⟩,
  ⟨451, 130, 8, 8, 66⟩,
  ⟨451, 192, 8, 8, 66⟩,
  ⟨451, 194, 6, 10, 78⟩,
  ⟨451, 256, 8, 8, 40⟩,
  ⟨451, 257, 6, 10, 66⟩,
  ⟨451, 258, 8, 8, 66⟩,
  ⟨451, 320, 8, 8, 66⟩,
  ⟨451, 322, 6, 10, 78⟩,
  ⟨451, 384, 6, 10, 66⟩,
  ⟨451, 385, 6, 10, 76⟩,
  ⟨451, 386, 6, 10, 76⟩,
  ⟨451, 448, 6, 10, 76⟩,
  ⟨451, 450, 6, 10, 78⟩,
  ⟨452, 4, 10, 8, 38⟩,
  ⟨452, 64, 10, 8, 38⟩,
  ⟨452, 68, 8, 8, 56⟩,
  ⟨452, 128, 8, 10, 38⟩,
  ⟨452, 132, 8, 10, 56⟩,
  ⟨452, 192, 8, 10, 56⟩,
  ⟨452, 196, 8, 10, 58⟩,
  ⟨452, 256, 8, 10, 38⟩,
  ⟨452, 260, 8, 10, 56⟩,
  ⟨452, 320, 8, 10, 56⟩,
  ⟨452, 324, 8, 10, 58⟩,
  ⟨452, 384, 6, 10, 56⟩,
  ⟨452, 388, 6, 12, 58⟩,
  ⟨452, 448, 6, 12, 58⟩,
  ⟨452, 452, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange448Keys : erdos1011PriceS10A6L7EdgeRange448Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange448Domain 448 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange448Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange448Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange448 {R J : Nat}
    (hR : 448 ≤ R ∧ R < 453) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange448Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange448Keys erdos1011PriceS10A6L7EdgeRange448Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange448
