import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange465Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange465Table : List Erdos1011PriceWitness := [
  ⟨465, 1, 8, 8, 44⟩,
  ⟨465, 16, 8, 6, 42⟩,
  ⟨465, 17, 8, 8, 68⟩,
  ⟨465, 64, 8, 6, 44⟩,
  ⟨465, 80, 8, 8, 68⟩,
  ⟨465, 128, 8, 8, 44⟩,
  ⟨465, 129, 8, 10, 70⟩,
  ⟨465, 144, 8, 8, 68⟩,
  ⟨465, 145, 8, 10, 80⟩,
  ⟨465, 192, 8, 8, 70⟩,
  ⟨465, 208, 8, 10, 80⟩,
  ⟨465, 256, 8, 8, 44⟩,
  ⟨465, 257, 8, 10, 70⟩,
  ⟨465, 272, 8, 8, 68⟩,
  ⟨465, 273, 8, 10, 80⟩,
  ⟨465, 320, 8, 8, 70⟩,
  ⟨465, 336, 8, 10, 80⟩,
  ⟨465, 384, 6, 10, 64⟩,
  ⟨465, 385, 6, 10, 74⟩,
  ⟨465, 400, 6, 10, 74⟩,
  ⟨465, 401, 6, 10, 74⟩,
  ⟨465, 448, 6, 10, 74⟩,
  ⟨465, 464, 6, 10, 76⟩,
  ⟨466, 2, 8, 6, 48⟩,
  ⟨466, 16, 8, 6, 48⟩,
  ⟨466, 18, 8, 6, 72⟩,
  ⟨466, 64, 8, 6, 46⟩,
  ⟨466, 66, 8, 6, 72⟩,
  ⟨466, 80, 8, 6, 72⟩,
  ⟨466, 82, 8, 8, 80⟩,
  ⟨466, 128, 8, 10, 46⟩,
  ⟨466, 130, 8, 10, 72⟩,
  ⟨466, 144, 8, 10, 72⟩,
  ⟨466, 146, 8, 10, 82⟩,
  ⟨466, 192, 8, 8, 72⟩,
  ⟨466, 194, 8, 10, 82⟩,
  ⟨466, 208, 8, 10, 82⟩,
  ⟨466, 210, 8, 10, 76⟩,
  ⟨466, 256, 8, 10, 46⟩,
  ⟨466, 258, 8, 10, 72⟩,
  ⟨466, 272, 8, 10, 72⟩,
  ⟨466, 274, 8, 10, 82⟩,
  ⟨466, 320, 8, 8, 72⟩,
  ⟨466, 322, 8, 10, 82⟩,
  ⟨466, 336, 8, 10, 82⟩,
  ⟨466, 338, 8, 10, 76⟩,
  ⟨466, 384, 6, 10, 64⟩,
  ⟨466, 386, 4, 10, 74⟩,
  ⟨466, 400, 4, 10, 74⟩,
  ⟨466, 402, 4, 10, 68⟩,
  ⟨466, 448, 6, 10, 74⟩,
  ⟨466, 450, 4, 10, 74⟩,
  ⟨466, 464, 4, 10, 74⟩,
  ⟨466, 466, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange465Keys : erdos1011PriceS10A6L7EdgeRange465Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange465Domain 465 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange465Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange465Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange465 {R J : Nat}
    (hR : 465 ≤ R ∧ R < 467) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange465Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange465Keys erdos1011PriceS10A6L7EdgeRange465Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange465
