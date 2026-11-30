//! Unit tests for the token bank probes.

use crate::*;

const USER: u32 = 0;
const COLON: u32 = 1;
const WHAT: u32 = 2;
const IS: u32 = 3;
const ASSISTANT: u32 = 4;
const THE: u32 = 5;
const PARIS: u32 = 6;
const BERLIN: u32 = 7;
const NEWLINE: u32 = 8;
const CAPITAL: u32 = 9;
const OF: u32 = 10;
const FRANCE: u32 = 11;
const A: u32 = 12;
const CREDIT: u32 = 13;
const SCORE: u32 = 14;
const BASED: u32 = 15;
const OFF: u32 = 16;
const INFO: u32 = 17;
const PERIOD: u32 = 18;
const QUESTION: u32 = 19;

fn token_bytes() -> Vec<Vec<u8>> {
    [
        "User",
        ":",
        " What",
        " is",
        "Assistant",
        " The",
        " Paris",
        " Berlin",
        "\n",
        " capital",
        " of",
        " France",
        " a",
        " credit",
        " score",
        " based",
        " off",
        " information",
        ".",
        "?",
    ]
    .iter()
    .map(|word| word.as_bytes().to_vec())
    .collect()
}

/// `User: What is` / `Assistant: The <answer>` with one answer token.
fn doc(answer: u32) -> Vec<u32> {
    vec![
        USER, COLON, WHAT, IS, ASSISTANT, COLON, THE, answer, NEWLINE,
    ]
}

fn table(answers: &[u32]) -> TurnTable {
    let docs: Vec<Vec<u32>> = answers.iter().map(|&answer| doc(answer)).collect();
    let refs: Vec<&[u32]> = docs.iter().map(Vec::as_slice).collect();
    TurnTable::fit(&refs, &token_bytes())
}

#[test]
fn doc_turns_caps_the_answer_and_keeps_the_full_line() {
    let mut doc = vec![USER, COLON, WHAT, IS, ASSISTANT, COLON, THE];
    doc.extend_from_slice(&[PARIS; 40]);
    doc.push(NEWLINE);
    let turns = doc_turns(&doc, &token_bytes());
    assert_eq!(turns.len(), 1);
    let turn = &turns[0];
    assert_eq!(&doc[turn.question.clone()], &[WHAT, IS]);
    assert_eq!(turn.answer.end - turn.answer.start, TURN_SPAN_MAX);
    assert_eq!(turn.full.end - turn.full.start, 1 + 40 + 1);
    assert!(doc[turn.full.clone()].starts_with(&doc[turn.answer.clone()]));
}

#[test]
fn a_shared_answer_prefix_with_two_spans_declines() {
    let table = table(&[PARIS, BERLIN]);
    assert!(table.read(&[WHAT, IS]).is_none());
}

#[test]
fn a_repeated_span_fires() {
    let table = table(&[PARIS, PARIS]);
    let probe = table
        .read(&[WHAT, IS])
        .expect("the repeated span is a strict majority of the answer lane");
    assert_eq!(probe.span, vec![THE, PARIS, NEWLINE]);
}

fn stop_words(token_bytes: &[Vec<u8>]) -> Vec<bool> {
    token_bytes
        .iter()
        .map(|bytes| bytes.iter().any(|&byte| byte == b'.' || byte == b'\n'))
        .collect()
}

#[test]
fn relation_index_reads_the_complement_relation() {
    let tb = token_bytes();
    let stop = stop_words(&tb);
    let sentence = vec![PARIS, IS, THE, CAPITAL, OF, FRANCE, PERIOD];
    let index = RelationIndex::fit(&[sentence.as_slice()], &tb, &stop);
    let question = vec![WHAT, IS, THE, CAPITAL, OF, FRANCE, QUESTION];
    assert_eq!(index.read(&question, &tb), Some(vec![PARIS]));
}

#[test]
fn relation_index_declines_two_answers_for_one_key() {
    let tb = token_bytes();
    let stop = stop_words(&tb);
    let docs = [
        vec![PARIS, IS, THE, CAPITAL, OF, FRANCE, PERIOD],
        vec![BERLIN, IS, THE, CAPITAL, OF, FRANCE, PERIOD],
    ];
    let refs: Vec<&[u32]> = docs.iter().map(Vec::as_slice).collect();
    let index = RelationIndex::fit(&refs, &tb, &stop);
    let question = vec![WHAT, IS, THE, CAPITAL, OF, FRANCE, QUESTION];
    assert!(index.read(&question, &tb).is_none());
}

#[test]
fn relation_index_does_not_answer_a_bare_subject() {
    let tb = token_bytes();
    let stop = stop_words(&tb);
    let sentence = vec![A, CREDIT, SCORE, IS, BASED, OFF, INFO, PERIOD];
    let index = RelationIndex::fit(&[sentence.as_slice()], &tb, &stop);
    let question = vec![WHAT, IS, A, CREDIT, SCORE, QUESTION];
    assert!(index.read(&question, &tb).is_none());
}

#[test]
fn relation_index_declines_a_key_ending_in_a_function_word() {
    let tb = token_bytes();
    let stop = stop_words(&tb);
    let sentence = vec![PARIS, IS, THE, CAPITAL, OF, PERIOD];
    let index = RelationIndex::fit(&[sentence.as_slice()], &tb, &stop);
    let question = vec![WHAT, IS, THE, CAPITAL, OF, QUESTION];
    assert!(index.read(&question, &tb).is_none());
}

#[test]
fn question_sentence_takes_the_last_question() {
    let tb = token_bytes();
    let text = vec![
        WHAT, IS, THE, CAPITAL, OF, FRANCE, QUESTION, PARIS, IS, THE, CAPITAL, OF, FRANCE, PERIOD,
    ];
    assert_eq!(
        question_sentence(&text, &tb),
        &[WHAT, IS, THE, CAPITAL, OF, FRANCE, QUESTION]
    );
}

#[test]
fn a_corpus_contradiction_is_a_different_fact() {
    assert!(answers_contradict("Berlin", "Paris"));
    assert!(answers_contradict("Berlin.", " Paris "));
    assert!(!answers_contradict("Paris", "Paris."));
    assert!(!answers_contradict("New York", "New York City"));
    assert!(!answers_contradict("", "Paris"));
}

#[test]
fn a_corpus_sentence_refuses_a_false_declaration() {
    let tb = token_bytes();
    let stop = stop_words(&tb);
    let cue: Vec<bool> = tb.iter().map(|bytes| bytes.as_slice() == b" is").collect();
    let fit = vec![THE, CAPITAL, OF, FRANCE, IS, PARIS, PERIOD];
    let ranges = vec![(0, fit.len())];
    let question = vec![WHAT, IS, THE, CAPITAL, OF, FRANCE, QUESTION];
    assert_eq!(
        corpus_contradiction(&fit, &ranges, &question, "Berlin", &tb, &stop, &cue),
        Some(" Paris".to_string())
    );
    assert_eq!(
        corpus_contradiction(&fit, &ranges, &question, "Paris", &tb, &stop, &cue),
        None
    );
    let other = vec![WHAT, IS, THE, CAPITAL, OF, BERLIN, QUESTION];
    assert_eq!(
        corpus_contradiction(&fit, &ranges, &other, "Bonn", &tb, &stop, &cue),
        None,
        "a question the corpus cannot read has no contradiction"
    );
}

#[test]
fn head_admission_needs_a_hundred_fires_and_precision() {
    assert!(head_admitted(100, 1.0));
    assert!(head_admitted(150, 0.95));
    assert!(!head_admitted(85, 1.0));
    assert!(!head_admitted(100, 0.50));
    assert!(!head_admitted(6, 0.50));
}
