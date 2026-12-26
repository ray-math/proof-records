import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range448Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range448Table : List Erdos1011PriceWitness := [
  ⟨448, 64, 10, 10, 30⟩,
  ⟨448, 128, 10, 10, 30⟩,
  ⟨448, 192, 10, 10, 40⟩,
  ⟨448, 256, 10, 10, 30⟩,
  ⟨448, 320, 10, 10, 40⟩,
  ⟨448, 384, 10, 10, 40⟩,
  ⟨448, 448, 0, 10, 30⟩,
  ⟨449, 1, 10, 8, 38⟩,
  ⟨449, 64, 10, 10, 40⟩,
  ⟨449, 65, 10, 10, 60⟩,
  ⟨449, 128, 10, 10, 40⟩,
  ⟨449, 129, 10, 10, 60⟩,
  ⟨449, 192, 8, 10, 58⟩,
  ⟨449, 193, 8, 10, 60⟩,
  ⟨449, 256, 10, 10, 40⟩,
  ⟨449, 257, 10, 10, 60⟩,
  ⟨449, 320, 8, 10, 58⟩,
  ⟨449, 321, 8, 10, 60⟩,
  ⟨449, 384, 8, 10, 58⟩,
  ⟨449, 385, 8, 10, 60⟩,
  ⟨449, 448, 6, 10, 52⟩,
  ⟨449, 449, 0, 10, 40⟩,
  ⟨450, 2, 10, 8, 38⟩,
  ⟨450, 64, 10, 10, 40⟩,
  ⟨450, 66, 10, 10, 60⟩,
  ⟨450, 128, 10, 10, 40⟩,
  ⟨450, 130, 10, 10, 60⟩,
  ⟨450, 192, 8, 10, 58⟩,
  ⟨450, 194, 8, 10, 60⟩,
  ⟨450, 256, 10, 10, 40⟩,
  ⟨450, 258, 10, 10, 60⟩,
  ⟨450, 320, 8, 10, 58⟩,
  ⟨450, 322, 8, 10, 60⟩,
  ⟨450, 384, 8, 10, 58⟩,
  ⟨450, 386, 8, 10, 60⟩,
  ⟨450, 448, 6, 10, 52⟩,
  ⟨450, 450, 0, 10, 40⟩,
  ⟨451, 1, 8, 8, 46⟩,
  ⟨451, 2, 8, 8, 46⟩,
  ⟨451, 64, 8, 8, 46⟩,
  ⟨451, 65, 8, 10, 72⟩,
  ⟨451, 66, 8, 10, 72⟩,
  ⟨451, 128, 8, 8, 46⟩,
  ⟨451, 129, 8, 10, 72⟩,
  ⟨451, 130, 8, 10, 72⟩,
  ⟨451, 192, 8, 10, 70⟩,
  ⟨451, 193, 8, 10, 80⟩,
  ⟨451, 194, 8, 10, 80⟩,
  ⟨451, 256, 8, 8, 46⟩,
  ⟨451, 257, 8, 10, 72⟩,
  ⟨451, 258, 8, 10, 72⟩,
  ⟨451, 320, 8, 10, 70⟩,
  ⟨451, 321, 8, 10, 80⟩,
  ⟨451, 322, 8, 10, 80⟩,
  ⟨451, 384, 8, 10, 70⟩,
  ⟨451, 385, 8, 10, 80⟩,
  ⟨451, 386, 8, 10, 80⟩,
  ⟨451, 448, 6, 10, 74⟩,
  ⟨451, 449, 6, 10, 68⟩,
  ⟨451, 450, 6, 10, 68⟩,
  ⟨452, 4, 10, 8, 38⟩,
  ⟨452, 64, 10, 10, 40⟩,
  ⟨452, 68, 10, 10, 60⟩,
  ⟨452, 128, 10, 10, 40⟩,
  ⟨452, 132, 10, 10, 60⟩,
  ⟨452, 192, 8, 10, 58⟩,
  ⟨452, 196, 8, 10, 60⟩,
  ⟨452, 256, 10, 10, 40⟩,
  ⟨452, 260, 10, 10, 60⟩,
  ⟨452, 320, 8, 10, 58⟩,
  ⟨452, 324, 8, 10, 60⟩,
  ⟨452, 384, 8, 10, 58⟩,
  ⟨452, 388, 8, 10, 60⟩,
  ⟨452, 448, 6, 10, 52⟩,
  ⟨452, 452, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range448Keys : erdos1011PriceS10A5L5Range448Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range448Domain 448 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range448Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range448Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range448 {R J : Nat}
    (hR : 448 ≤ R ∧ R < 453) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range448Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range448Keys erdos1011PriceS10A5L5Range448Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range448
