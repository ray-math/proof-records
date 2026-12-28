import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange480Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange480Table : List Erdos1011PriceWitness := [
  ⟨480, 32, 8, 8, 36⟩,
  ⟨480, 64, 8, 8, 36⟩,
  ⟨480, 128, 8, 8, 36⟩,
  ⟨480, 160, 8, 10, 54⟩,
  ⟨480, 192, 8, 10, 54⟩,
  ⟨480, 256, 8, 8, 36⟩,
  ⟨480, 288, 8, 10, 54⟩,
  ⟨480, 320, 8, 10, 54⟩,
  ⟨480, 384, 8, 10, 54⟩,
  ⟨480, 416, 6, 12, 60⟩,
  ⟨480, 448, 6, 12, 60⟩,
  ⟨481, 1, 8, 6, 40⟩,
  ⟨481, 32, 8, 6, 40⟩,
  ⟨481, 33, 8, 8, 64⟩,
  ⟨481, 64, 8, 8, 40⟩,
  ⟨481, 128, 8, 8, 40⟩,
  ⟨481, 129, 8, 8, 66⟩,
  ⟨481, 160, 8, 8, 66⟩,
  ⟨481, 161, 6, 10, 78⟩,
  ⟨481, 192, 6, 10, 66⟩,
  ⟨481, 256, 8, 8, 40⟩,
  ⟨481, 257, 8, 8, 66⟩,
  ⟨481, 288, 8, 8, 66⟩,
  ⟨481, 289, 6, 10, 78⟩,
  ⟨481, 320, 6, 10, 66⟩,
  ⟨481, 384, 6, 10, 66⟩,
  ⟨481, 385, 6, 10, 76⟩,
  ⟨481, 416, 6, 10, 76⟩,
  ⟨481, 417, 6, 10, 78⟩,
  ⟨481, 448, 6, 10, 76⟩,
  ⟨482, 2, 8, 6, 42⟩,
  ⟨482, 32, 8, 8, 44⟩,
  ⟨482, 34, 8, 8, 68⟩,
  ⟨482, 64, 8, 6, 44⟩,
  ⟨482, 66, 8, 8, 68⟩,
  ⟨482, 128, 8, 8, 44⟩,
  ⟨482, 130, 8, 8, 68⟩,
  ⟨482, 160, 8, 10, 70⟩,
  ⟨482, 162, 8, 10, 80⟩,
  ⟨482, 192, 8, 8, 70⟩,
  ⟨482, 194, 8, 10, 80⟩,
  ⟨482, 256, 8, 8, 44⟩,
  ⟨482, 258, 8, 8, 68⟩,
  ⟨482, 288, 8, 10, 70⟩,
  ⟨482, 290, 8, 10, 80⟩,
  ⟨482, 320, 8, 8, 70⟩,
  ⟨482, 322, 8, 10, 80⟩,
  ⟨482, 384, 6, 10, 64⟩,
  ⟨482, 386, 6, 10, 74⟩,
  ⟨482, 416, 6, 10, 74⟩,
  ⟨482, 418, 6, 10, 74⟩,
  ⟨482, 448, 6, 10, 74⟩,
  ⟨482, 450, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange480Keys : erdos1011PriceS10A6L7EdgeRange480Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange480Domain 480 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange480Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange480Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange480 {R J : Nat}
    (hR : 480 ≤ R ∧ R < 483) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange480Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange480Keys erdos1011PriceS10A6L7EdgeRange480Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange480
