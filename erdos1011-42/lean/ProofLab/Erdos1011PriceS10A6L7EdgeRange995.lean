import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange995Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange995Table : List Erdos1011PriceWitness := [
  ⟨995, 1, 4, 4, 38⟩,
  ⟨995, 2, 4, 4, 38⟩,
  ⟨995, 32, 4, 4, 38⟩,
  ⟨995, 33, 4, 6, 60⟩,
  ⟨995, 34, 4, 4, 60⟩,
  ⟨995, 64, 4, 4, 38⟩,
  ⟨995, 66, 4, 6, 60⟩,
  ⟨995, 128, 4, 4, 38⟩,
  ⟨995, 129, 4, 6, 60⟩,
  ⟨995, 130, 4, 6, 60⟩,
  ⟨995, 160, 4, 6, 60⟩,
  ⟨995, 161, 4, 6, 78⟩,
  ⟨995, 162, 4, 6, 76⟩,
  ⟨995, 192, 4, 6, 60⟩,
  ⟨995, 194, 4, 6, 78⟩,
  ⟨995, 256, 4, 4, 38⟩,
  ⟨995, 257, 4, 6, 60⟩,
  ⟨995, 258, 4, 6, 60⟩,
  ⟨995, 288, 4, 6, 60⟩,
  ⟨995, 289, 4, 6, 78⟩,
  ⟨995, 290, 4, 6, 76⟩,
  ⟨995, 320, 4, 6, 60⟩,
  ⟨995, 322, 4, 6, 78⟩,
  ⟨995, 384, 4, 6, 60⟩,
  ⟨995, 385, 4, 8, 78⟩,
  ⟨995, 386, 4, 6, 78⟩,
  ⟨995, 416, 4, 6, 78⟩,
  ⟨995, 417, 4, 8, 90⟩,
  ⟨995, 418, 4, 8, 88⟩,
  ⟨995, 448, 4, 8, 78⟩,
  ⟨995, 450, 4, 8, 90⟩,
  ⟨995, 512, 4, 4, 38⟩,
  ⟨995, 513, 4, 6, 60⟩,
  ⟨995, 514, 4, 6, 60⟩,
  ⟨995, 544, 4, 6, 60⟩,
  ⟨995, 545, 4, 6, 78⟩,
  ⟨995, 546, 4, 6, 76⟩,
  ⟨995, 576, 4, 6, 60⟩,
  ⟨995, 578, 4, 6, 78⟩,
  ⟨995, 640, 4, 6, 60⟩,
  ⟨995, 641, 4, 8, 78⟩,
  ⟨995, 642, 4, 6, 78⟩,
  ⟨995, 672, 4, 6, 78⟩,
  ⟨995, 673, 4, 8, 90⟩,
  ⟨995, 674, 4, 8, 88⟩,
  ⟨995, 704, 4, 8, 78⟩,
  ⟨995, 706, 4, 8, 90⟩,
  ⟨995, 768, 4, 6, 60⟩,
  ⟨995, 769, 4, 8, 78⟩,
  ⟨995, 770, 4, 6, 78⟩,
  ⟨995, 800, 4, 6, 78⟩,
  ⟨995, 801, 4, 8, 90⟩,
  ⟨995, 802, 4, 8, 88⟩,
  ⟨995, 832, 4, 8, 78⟩,
  ⟨995, 834, 4, 8, 90⟩,
  ⟨995, 896, 4, 8, 78⟩,
  ⟨995, 897, 3, 10, 88⟩,
  ⟨995, 898, 3, 9, 89⟩,
  ⟨995, 928, 3, 9, 89⟩,
  ⟨995, 929, 2, 10, 94⟩,
  ⟨995, 930, 2, 10, 92⟩,
  ⟨995, 960, 3, 10, 88⟩,
  ⟨995, 962, 2, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange995Keys : erdos1011PriceS10A6L7EdgeRange995Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange995Domain 995 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange995Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange995Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange995 {R J : Nat}
    (hR : 995 ≤ R ∧ R < 996) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange995Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange995Keys erdos1011PriceS10A6L7EdgeRange995Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange995
