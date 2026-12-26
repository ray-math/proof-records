import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange485Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange485Table : List Erdos1011PriceWitness := [
  ⟨485, 1, 8, 6, 46⟩,
  ⟨485, 4, 8, 4, 46⟩,
  ⟨485, 5, 6, 6, 76⟩,
  ⟨485, 32, 8, 6, 48⟩,
  ⟨485, 33, 6, 6, 76⟩,
  ⟨485, 36, 6, 6, 74⟩,
  ⟨485, 37, 6, 8, 90⟩,
  ⟨485, 64, 6, 8, 48⟩,
  ⟨485, 68, 6, 8, 74⟩,
  ⟨485, 128, 6, 8, 48⟩,
  ⟨485, 129, 6, 8, 74⟩,
  ⟨485, 132, 6, 8, 74⟩,
  ⟨485, 133, 6, 8, 90⟩,
  ⟨485, 160, 6, 8, 74⟩,
  ⟨485, 161, 6, 8, 90⟩,
  ⟨485, 164, 6, 8, 88⟩,
  ⟨485, 165, 6, 8, 96⟩,
  ⟨485, 192, 6, 8, 74⟩,
  ⟨485, 196, 6, 8, 90⟩,
  ⟨485, 256, 6, 8, 48⟩,
  ⟨485, 257, 6, 8, 74⟩,
  ⟨485, 260, 6, 8, 74⟩,
  ⟨485, 261, 6, 8, 90⟩,
  ⟨485, 288, 6, 8, 74⟩,
  ⟨485, 289, 6, 8, 90⟩,
  ⟨485, 292, 6, 8, 88⟩,
  ⟨485, 293, 6, 8, 96⟩,
  ⟨485, 320, 6, 8, 74⟩,
  ⟨485, 324, 6, 8, 90⟩,
  ⟨485, 384, 6, 8, 74⟩,
  ⟨485, 385, 6, 10, 90⟩,
  ⟨485, 388, 6, 8, 90⟩,
  ⟨485, 389, 6, 10, 96⟩,
  ⟨485, 416, 6, 10, 90⟩,
  ⟨485, 417, 4, 10, 96⟩,
  ⟨485, 420, 6, 10, 94⟩,
  ⟨485, 421, 6, 10, 92⟩,
  ⟨485, 448, 4, 10, 86⟩,
  ⟨485, 452, 4, 10, 92⟩,
  ⟨486, 2, 8, 6, 46⟩,
  ⟨486, 4, 6, 6, 48⟩,
  ⟨486, 32, 6, 6, 48⟩,
  ⟨486, 34, 6, 6, 74⟩,
  ⟨486, 36, 6, 8, 72⟩,
  ⟨486, 64, 8, 6, 46⟩,
  ⟨486, 66, 6, 6, 76⟩,
  ⟨486, 68, 6, 6, 74⟩,
  ⟨486, 128, 6, 8, 46⟩,
  ⟨486, 130, 6, 8, 72⟩,
  ⟨486, 132, 6, 8, 72⟩,
  ⟨486, 160, 6, 8, 72⟩,
  ⟨486, 162, 6, 8, 88⟩,
  ⟨486, 164, 6, 8, 88⟩,
  ⟨486, 192, 6, 8, 72⟩,
  ⟨486, 194, 6, 8, 90⟩,
  ⟨486, 196, 6, 8, 88⟩,
  ⟨486, 256, 6, 8, 46⟩,
  ⟨486, 258, 6, 8, 72⟩,
  ⟨486, 260, 6, 8, 72⟩,
  ⟨486, 288, 6, 8, 72⟩,
  ⟨486, 290, 6, 8, 88⟩,
  ⟨486, 292, 6, 8, 88⟩,
  ⟨486, 320, 6, 8, 72⟩,
  ⟨486, 322, 6, 8, 90⟩,
  ⟨486, 324, 6, 8, 88⟩,
  ⟨486, 384, 6, 8, 72⟩,
  ⟨486, 386, 6, 10, 88⟩,
  ⟨486, 388, 4, 10, 86⟩,
  ⟨486, 416, 4, 10, 86⟩,
  ⟨486, 418, 4, 10, 90⟩,
  ⟨486, 420, 4, 10, 86⟩,
  ⟨486, 448, 6, 10, 88⟩,
  ⟨486, 450, 4, 10, 96⟩,
  ⟨486, 452, 4, 10, 90⟩]

theorem erdos1011PriceS10A6L7EdgeRange485Keys : erdos1011PriceS10A6L7EdgeRange485Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange485Domain 485 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange485Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange485Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange485 {R J : Nat}
    (hR : 485 ≤ R ∧ R < 487) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange485Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange485Keys erdos1011PriceS10A6L7EdgeRange485Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange485
